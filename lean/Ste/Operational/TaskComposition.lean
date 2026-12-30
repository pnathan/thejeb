import Ste.Operational.TaskData

/-! Exact deterministic operators under pre- and postprocessing. -/
namespace STE.Operational.TaskData

variable {T X Y Z U W : Type*}

/-- Equality of the output profiles on a set of data. -/
def operatorTasks (f : T → X → Y) (S : Set X) : Setoid T :=
  Setoid.ker (fun t => fun x : S => f t x.val)

/-- Equality of output profiles over a set of tasks. -/
def operatorData (f : T → X → Y) (D : Set T) : Setoid X :=
  Setoid.ker (fun x => fun t : D => f t.val x)

/-- The deterministic relation attached to an operator. -/
def graphRelation (f : T → X → Y) (t : T) (x : X) (y : Y) : Prop := y = f t x

theorem operatorTasks_eq_tasksOn (f : T → X → Y) (S : Set X) :
    operatorTasks f S = tasksOn (graphRelation f) S := by
  apply Setoid.ext
  intro t t'
  change ((fun x : S => f t x.val) = (fun x : S => f t' x.val)) ↔
    ((fun x : S => {y | y = f t x.val}) = (fun x : S => {y | y = f t' x.val}))
  constructor
  · intro h
    funext x
    rw [congrFun h x]
  · intro h
    funext x
    have e := congrFun h x
    have ht : f t x.val ∈ {y | y = f t x.val} := rfl
    have he : f t x.val ∈ {y | y = f t' x.val} := e ▸ ht
    exact he

theorem operatorData_eq_dataFor (f : T → X → Y) (D : Set T) :
    operatorData f D = dataFor (graphRelation f) D := by
  apply Setoid.ext
  intro x x'
  change ((fun t : D => f t.val x) = (fun t : D => f t.val x')) ↔
    ((fun t : D => {y | y = f t.val x}) = (fun t : D => {y | y = f t.val x'}))
  constructor
  · intro h
    funext t
    rw [congrFun h t]
  · intro h
    funext t
    have e := congrFun h t
    have ht : f t.val x ∈ {y | y = f t.val x} := rfl
    have he : f t.val x ∈ {y | y = f t.val x'} := e ▸ ht
    exact he

def compose (f : T → X → Y) (g : U → Y → Z) (ut : U × T) (x : X) : Z :=
  g ut.1 (f ut.2 x)

/-- The family of all postprocessed outputs, for a chosen set of processors. -/
def post (f : T → X → Y) (g : U → Y → Z) (D : Set U) (t : T) (x : X) : D → Z :=
  fun u => g u.val (f t x)

def JointlySeparates (g : U → Y → Z) (D : Set U) : Prop :=
  ∀ y z, (∀ u ∈ D, g u y = g u z) → y = z

theorem tasks_post_le (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set X) :
    operatorTasks f S ≤ operatorTasks (post f g D) S := by
  intro t t' h
  apply Setoid.ker_def.mpr
  funext x u
  exact congrArg (g u.val) (congrFun (Setoid.ker_def.mp h) x)

theorem data_post_le (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set T) :
    operatorData f S ≤ operatorData (post f g D) S := by
  intro x x' h
  apply Setoid.ker_def.mpr
  funext t u
  exact congrArg (g u.val) (congrFun (Setoid.ker_def.mp h) t)

theorem tasks_post_eq (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set X)
    (hsep : JointlySeparates g D) : operatorTasks f S = operatorTasks (post f g D) S := by
  apply le_antisymm (tasks_post_le f g D S)
  intro t t' h
  apply Setoid.ker_def.mpr
  funext x
  apply hsep
  intro u hu
  exact congrFun (congrFun (Setoid.ker_def.mp h) x) ⟨u,hu⟩

theorem data_post_eq (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set T)
    (hsep : JointlySeparates g D) : operatorData f S = operatorData (post f g D) S := by
  apply le_antisymm (data_post_le f g D S)
  intro x x' h
  apply Setoid.ker_def.mpr
  funext t
  apply hsep
  intro u hu
  exact congrFun (congrFun (Setoid.ker_def.mp h) t) ⟨u,hu⟩

theorem jointlySeparates_of_injective (g : U → Y → Z) (D : Set U)
    {u : U} (hu : u ∈ D) (hg : Function.Injective (g u)) : JointlySeparates g D :=
  fun _ _ h => hg (h u hu)

theorem tasks_scope (f : T → X → Y) {S S' : Set X} (h : S' ⊆ S) :
    operatorTasks f S ≤ operatorTasks f S' := by
  rw [operatorTasks_eq_tasksOn, operatorTasks_eq_tasksOn]
  exact tasks_restrict _ h

theorem data_scope (f : T → X → Y) {D D' : Set T} (h : D' ⊆ D) :
    operatorData f D ≤ operatorData f D' := by
  rw [operatorData_eq_dataFor, operatorData_eq_dataFor]
  exact data_restrict _ h

/-- Preprocessing restricts the data scope to the image and pulls the data relation back. -/
def pre (f : T → X → Y) (h : W → X) (t : T) (w : W) : Y := f t (h w)

theorem tasks_pre_image (f : T → X → Y) (h : W → X) (S : Set W) :
    operatorTasks (pre f h) S = operatorTasks f (h '' S) := by
  apply Setoid.ext
  intro t t'
  change (Setoid.ker (fun t => fun w : S => f t (h w.val))).r t t' ↔
    (Setoid.ker (fun t => fun x : h '' S => f t x.val)).r t t'
  rw [Setoid.ker_def, Setoid.ker_def, funext_iff, funext_iff]
  constructor
  · intro ht x
    obtain ⟨w,hw,hwx⟩ := x.property
    rw [← hwx]
    exact ht ⟨w,hw⟩
  · intro ht ⟨w,hw⟩
    exact ht ⟨h w, w, hw, rfl⟩

theorem data_pre (f : T → X → Y) (h : W → X) (D : Set T) :
    operatorData (pre f h) D = Setoid.comap h (operatorData f D) := rfl

/-- A rectangular family of composed tasks gives exactly the bundled postprofile. -/
theorem data_compose_profile (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set T) :
    operatorData (compose f g) (D ×ˢ S) = operatorData (post f g D) S := by
  apply Setoid.ext
  intro x y
  change (Setoid.ker (fun x => fun ut : D ×ˢ S => g ut.val.1 (f ut.val.2 x))).r x y ↔
    (Setoid.ker (fun x => fun t : S => fun u : D => g u.val (f t.val x))).r x y
  rw [Setoid.ker_def, Setoid.ker_def, funext_iff, funext_iff]
  constructor
  · intro h t
    funext u
    exact h ⟨(u.val,t.val),u.property,t.property⟩
  · intro h ⟨⟨u,t⟩,hu,ht⟩
    exact congrFun (h ⟨t,ht⟩) ⟨u,hu⟩

theorem data_compose_le (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set T) :
    operatorData f S ≤ operatorData (compose f g) (D ×ˢ S) := by
  rw [data_compose_profile]
  exact data_post_le f g D S

theorem data_compose_eq (f : T → X → Y) (g : U → Y → Z) (D : Set U) (S : Set T)
    (hsep : JointlySeparates g D) :
    operatorData f S = operatorData (compose f g) (D ×ˢ S) := by
  rw [data_compose_profile]
  exact data_post_eq f g D S hsep

theorem tasks_compose_fixed (f : T → X → Y) (g : U → Y → Z) (u : U) (S : Set X) :
    Setoid.comap (fun t => (u,t)) (operatorTasks (compose f g) S) =
      operatorTasks (fun t x => g u (f t x)) S := rfl

theorem tasks_compose_le (f : T → X → Y) (g : U → Y → Z) (u : U) (S : Set X) :
    operatorTasks f S ≤ Setoid.comap (fun t => (u,t)) (operatorTasks (compose f g) S) := by
  intro t t' h
  apply Setoid.ker_def.mpr
  funext x
  exact congrArg (g u) (congrFun (Setoid.ker_def.mp h) x)

theorem tasks_compose_eq (f : T → X → Y) (g : U → Y → Z) (u : U) (S : Set X)
    (hg : Function.Injective (g u)) :
    operatorTasks f S = Setoid.comap (fun t => (u,t)) (operatorTasks (compose f g) S) := by
  apply le_antisymm (tasks_compose_le f g u S)
  intro t t' h
  apply Setoid.ker_def.mpr
  funext x
  apply hg
  exact congrFun (Setoid.ker_def.mp h) x

/-- Constant postprocessing can strictly collapse distinct data. -/
def boolIdentity (_ : Unit) (x : Bool) : Bool := x
def boolConstant (_ : Unit) (_ : Bool) : Bool := false

theorem strict_postprocessing :
    operatorData boolIdentity Set.univ < operatorData (compose boolIdentity boolConstant) Set.univ := by
  have h1 : operatorData boolIdentity Set.univ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x y h
    have he := congrFun (Setoid.ker_def.mp h) ⟨(), Set.mem_univ _⟩
    exact he
  have h2 : operatorData (compose boolIdentity boolConstant) Set.univ = ⊤ := by
    apply Setoid.eq_top_iff.mpr
    intro x y
    apply Setoid.ker_def.mpr
    rfl
  rw [h1,h2]
  apply lt_of_le_of_ne bot_le
  intro h
  have bad := Setoid.eq_top_iff.mp h false true
  exact Bool.false_ne_true bad

end STE.Operational.TaskData
