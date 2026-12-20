import PathConditions
namespace Minc.Path
open Grid Kernel
variable {n : Nat} (F : (Fin n → Int) → Int)
    (zero : F (fun _ => 0) = 0)
    (add : ∀ x y, F (fun i => x i + y i) = F x + F y)

include zero add
omit zero in
private theorem Fsub (x y) : F (fun i => x i - y i) = F x - F y := by
  have h := add (fun i => x i-y i) y
  simp only [Int.sub_add_cancel] at h
  change F x = _ at h
  omega

private theorem Fmul (a : Nat) (x) : F (fun i => (a:Int)*x i) = (a:Int)*F x := by
  induction a with
  | zero => simp [zero]
  | succ a ih => simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,add,ih]

omit zero in
private theorem Fdir (A : Matrix n) (i j) :
    F (dir A i j) = F (row A i) - F (row A j) := by
  unfold dir Schur.diff
  simpa only [Int.one_mul] using Fsub F add (row A i) (row A j)

private theorem Fsum (A : Matrix n) (W : List (Fin n)) :
    F (fun j => ((W.map fun a => A a j).sum:Int)) = (W.map fun i => F (row A i)).sum := by
  induction W with
  | nil => simp [zero]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,add,ih]
    rfl

omit zero in
private theorem Fbound (A : Matrix n) (W : List (Fin n)) (K : Int)
    (hk : 0 ≤ K) (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → bounded K (F (dir A i j)))
    (i) (hi : i ∈ W) (j) (hj : j ∈ W) :
    bounded K (F (row A i)-F (row A j)) := by
  by_cases e : i = j
  · subst j; simp [bounded,hk]
  rw [← Fdir F add]
  exact h i hi j hj e

theorem mean_delta_bound (A : Matrix n) (W : List (Fin n)) (K : Int)
    (hk : 0 ≤ K) (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → bounded K (F (dir A i j)))
    (s) (hs : s ∈ W) :
    bounded ((W.length:Int)*K) (F (meanDelta A W s)) := by
  have aux (l : List (Fin n)) (hl : l ⊆ W) :
      bounded ((l.length:Int)*K)
        ((l.map fun i => F (row A i)).sum - (l.length:Int)*F (row A s)) := by
    induction l with
    | nil => simp [bounded]
    | cons a l ih =>
      have p := Fbound F add A W K hk h a (hl (by simp)) s hs
      have q := ih (fun _ hx => hl (List.mem_cons_of_mem _ hx))
      simp only [bounded,List.length_cons,List.map_cons,List.sum_cons,Int.natCast_succ,
        Int.add_mul,Int.one_mul] at p q ⊢
      omega
  change bounded _ (F (fun j => ((W.map fun a => A a j).sum:Int) - (W.length:Int)*row A s j))
  rw [Fsub F add,Fmul F zero add,Fsum F zero add]
  exact aux W (fun _ h => h)

theorem mean_path_bound (A : Matrix n) (U V : List (Fin n)) (N t : Nat)
    (nd : (U++V).Nodup) (size : U.length = V.length) (ht : t ≤ N)
    (K : Int) (hk : 0 ≤ K)
    (h : ∀ i ∈ U++V, ∀ j ∈ U++V, i ≠ j → bounded K (F (dir A i j)))
    (i) (hi : i ∈ U++V) (j) (hj : j ∈ U++V) :
    bounded ((N:Int)*U.length*K) (F (dir (meanPath A U V N t) i j)) := by
  have side (a) (ha : a ∈ U++V) :
      ∃ W : List (Fin n), W ⊆ U++V ∧ W.length = U.length ∧
      F (row (meanPath A U V N t) a) =
      (((N-t)*U.length:Nat):Int)*F (row A a)+(t:Int)*(W.map fun v => F (row A v)).sum := by
    obtain ⟨W,hw,mem⟩ : ∃ W, (W = U ∨ W = V) ∧ a ∈ W := by
      rcases List.mem_append.mp ha with m|m
      · exact ⟨U,.inl rfl,m⟩
      · exact ⟨V,.inr rfl,m⟩
    have len : W.length = U.length := by rcases hw with rfl|rfl <;> omega
    refine ⟨W,by rcases hw with rfl|rfl <;> simp,len,?_⟩
    have eq : row (meanPath A U V N t) a = fun j =>
        (((N-t)*U.length:Nat):Int)*row A a j+(t:Int)*((W.map fun v => A v j).sum:Int) := by
      funext j
      simp only [row,meanPath_inside A N t nd hw mem,len,Int.natCast_add,Int.natCast_mul]
    rw [eq,add,Fmul F zero add,Fmul F zero add,Fsum F zero add]
  have aux (X Y : List (Fin n)) (hx : X ⊆ U++V) (hy : Y ⊆ U++V)
      (len : X.length = Y.length) :
      bounded ((X.length:Int)*K)
        ((X.map fun a => F (row A a)).sum - (Y.map fun a => F (row A a)).sum) := by
    induction X generalizing Y with
    | nil => cases Y <;> simp [bounded] at len ⊢
    | cons a X ih =>
      cases Y with
      | nil => simp at len
      | cons b Y =>
        have p := Fbound F add A _ K hk h a (hx (by simp)) b (hy (by simp))
        have q := ih Y (fun _ h => hx (List.mem_cons_of_mem _ h))
          (fun _ h => hy (List.mem_cons_of_mem _ h)) (by simpa using len)
        simp only [bounded,List.length_cons,List.map_cons,List.sum_cons,Int.natCast_succ,
          Int.add_mul,Int.one_mul] at p q ⊢
        omega
  obtain ⟨X,hx,lx,ex⟩ := side i hi
  obtain ⟨Y,hy,ly,ey⟩ := side j hj
  have p := Fbound F add A _ K hk h i hi j hj
  have q := aux X Y hx hy (lx.trans ly.symm)
  rw [lx] at q
  have mul (c : Nat) {b v : Int} (hv : bounded b v) : bounded ((c:Int)*b) ((c:Int)*v) := by
    rw [bounded,← Int.mul_neg]
    exact ⟨Int.mul_le_mul_of_nonneg_left hv.1 (Int.ofNat_nonneg _),
      Int.mul_le_mul_of_nonneg_left hv.2 (Int.ofNat_nonneg _)⟩
  have p' := mul ((N-t)*U.length) p
  have q' := mul t q
  have eq : (N:Int)*U.length*K = (((N-t)*U.length:Nat):Int)*K+(t:Int)*(U.length*K) := by
    rw [Int.natCast_mul,show ((N-t:Nat):Int)=(N:Int)-t by omega,Int.sub_mul,Int.sub_mul,Int.mul_assoc (t:Int)]
    omega
  rw [Fdir F add,ex,ey,eq]
  simp only [bounded,Int.mul_sub] at p' q' ⊢
  omega
end Minc.Path
