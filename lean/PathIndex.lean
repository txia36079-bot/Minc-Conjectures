import GridSplit
namespace Minc.Path
open Grid Kernel
variable {n : Nat}

inductive Index (n : Nat) where
  | mass
  | grad (a u v : Fin n)
  | form (a b u v : Fin n)

def valid (I : List (Fin n)) : Index n → Prop
  | .mass => True
  | .grad a u v => a ∈ I ∧ u ∈ I ∧ v ∈ I ∧ u ≠ v
  | .form a b u v => a ∈ I ∧ b ∈ I ∧ u ∈ I ∧ v ∈ I ∧ a ≠ b ∧ u ≠ v

abbrev Coord (I : List (Fin n)) := { i : Index n // valid I i }

def degree : Index n → Nat
  | .mass => n
  | .grad a _ _ => ((List.finRange n).erase a).length
  | .form a b _ _ => (rest a b).length

def dir (A : Matrix n) (u v : Fin n) := Schur.diff 1 1 (row A u) (row A v)

def value (A B : Matrix n) : Index n → Int
  | .mass => per B
  | .grad a u v => gradient B a (dir A u v)
  | .form a b u v => (per A:Int)*H B a b (dir A u v) (dir A u v)

open Classical in
theorem finite_coord (I : List (Fin n)) : ∃ l : List (Coord I), ∀ i, i ∈ l := by
  let raw : List (Index n) := Index.mass ::
    ((I.flatMap fun a => I.flatMap fun u => I.map fun v => Index.grad a u v) ++
    (I.flatMap fun a => I.flatMap fun b => I.flatMap fun u => I.map fun v => Index.form a b u v))
  let l := raw.filter (fun i => decide (valid I i))
  have h : ∀ i ∈ l, valid I i := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  refine ⟨l.attachWith _ h,?_⟩
  rintro ⟨i,hi⟩
  apply (List.mem_attachWith h _).mpr
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true hi⟩
  change i ∈ raw
  cases i with
  | mass => exact List.mem_cons_self
  | grad a u v =>
    obtain ⟨ha,hu,hv,_⟩ := hi
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨a,ha,List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩⟩)))
  | form a b u v =>
    obtain ⟨ha,hb,hu,hv,_⟩ := hi
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr
        ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩⟩⟩)))

def changeAt (A B : Matrix n) (U V : List (Fin n)) : Index n → Int
  | .mass => variation B (pathDelta A U V) (List.finRange n) (List.finRange n)
  | .grad a u v => gradChange A B U a (dir A u v) + gradChange A B V a (dir A u v)
  | .form a b u v => (per A:Int)*(formChange A B U a b (dir A u v) + formChange A B V a b (dir A u v))

theorem taylor (A : Matrix n) (U V : List (Fin n)) (nd : (U++V).Nodup) (i : Index n) :
    Taylor (degree i) (fun N t => value A (meanPath A U V N t) i)
      (fun N t => changeAt A (meanPath A U V N t) U V i) := by
  cases i with
  | mass => exact meanPath_per A U V
  | grad a u v => exact grad_taylor A U V nd a (dir A u v)
  | form a b u v => exact (hess_taylor A U V nd a b (dir A u v)).scale (per A)
end Minc.Path
