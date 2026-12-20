import Std

namespace Minc

/-- Convert the absolute triple error into a relative quadratic bound.
Use 3P ≤ 4(P-m), 4D ≤ 5P, and P² ≤ k m². -/
theorem relative_gap (P m U D V k : Int)
    (pk : 0 < k) (pm : 0 ≤ m) (pp : 0 < P) (small : 4*m ≤ P)
    (floor : P*P ≤ k*(m*m)) (u : P-m ≤ U) (d : D ≤ P+m)
    (g : 0 ≤ U*U-V*D)
    (h : k*((P-m)*(U*U-V*D)) ≤ D*(45*(k*(m*m))+54*((P-m)*P))) :
    (P*P)*(U*U-V*D) ≤ 400*(m*m)*(U*U) := by
  let G := U*U-V*D
  let E := 45*(k*(m*m))+54*((P-m)*P)
  have hp := Int.le_of_lt pp
  have hpm : 0 ≤ P-m := by omega
  have hp2 := Int.mul_nonneg hp hp
  have hn := Int.mul_nonneg hpm hp
  have ht := Int.mul_le_mul_of_nonneg_right (show P-m ≤ P by omega) hp
  have epos : 0 ≤ E := by unfold E; omega
  have eup : E ≤ 99 * (k*(m*m)) := by unfold E; omega
  have l := Int.mul_le_mul_of_nonneg_right (show 3*P ≤ 4*(P-m) by omega) g
  have ll := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt pk)
  have r := Int.mul_le_mul_of_nonneg_right (show 4*D ≤ 5*P by omega) epos
  have rr := Int.mul_le_mul_of_nonneg_left eup hp
  have absGap : G ≤ 165*(m*m) := by
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pk pp)
    change k*((P-m)*G) ≤ D*E at h
    change k*(3*P*G) ≤ k*(4*(P-m)*G) at ll
    rw [Int.mul_assoc 3, Int.mul_assoc 4, Int.mul_left_comm k 3, Int.mul_left_comm k 4] at ll
    rw [Int.mul_assoc 4, Int.mul_assoc 5] at r
    rw [Int.mul_left_comm P 99, Int.mul_left_comm P k] at rr
    rw [Int.mul_left_comm (k*P) 165, Int.mul_assoc k, Int.mul_assoc k]
    omega
  have hu : 0 ≤ U := by omega
  have t := Int.mul_le_mul_of_nonneg_right (show 3*P ≤ 4*U by omega) hp
  have s := Int.mul_le_mul_of_nonneg_left (show 3*P ≤ 4*U by omega) hu
  rw [Int.mul_assoc 3, Int.mul_assoc 4] at t
  rw [Int.mul_left_comm U 3, Int.mul_left_comm U 4] at s
  have hsq : P*P ≤ 2*(U*U) := by omega
  have b := Int.mul_le_mul_of_nonneg_right hsq g
  have c := Int.mul_le_mul_of_nonneg_left absGap (Int.mul_nonneg hu hu)
  have w := Int.mul_nonneg (Int.mul_nonneg hu hu) (Int.mul_nonneg pm pm)
  rw [Int.mul_assoc 2] at b
  rw [Int.mul_left_comm (U*U) 165] at c
  rw [Int.mul_assoc 400, Int.mul_comm (m*m) (U*U)]
  unfold G at c
  omega

end Minc
