import RationalOptimize

namespace Minc

private theorem square_le {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y :=
  Int.mul_le_mul h h hx (Int.le_trans hx h)

/-- Choose the largest admissible integral scale. The rounding costs at
most a factor two, independently of the rational test used afterward. -/
theorem optimize_band (P m B W X : Int) (hp : 0 < P) (hm : 0 < m)
    (width : 1000*m ≤ P) (hb : 0 < B) (hw : 0 ≤ W)
    (test : ∀ R D S : Int, 0 ≤ R → 220*m*R ≤ P → 0 < D → S*S*W ≤ D*D*B →
      -(4000*D*B) ≤ 6*(R*R*S*X) ∧ 6*(R*R*S*X) ≤ 4000*D*B) :
    (P*P*X)*(P*P*X) ≤ (440*440*8000*m*m)*(440*440*8000*m*m)*B*W := by
  let R := P / (220*m)
  have dm : 0 < 220*m := by omega
  have rem := Int.emod_add_ediv P (220*m)
  have lo := Int.emod_nonneg P (show 220*m ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos P dm
  have admiss : 220*m*R ≤ P := by unfold R; omega
  have lower : P ≤ 440*m*R := by
    rw [Int.mul_assoc]
    rw [Int.mul_assoc 220] at rem
    unfold R
    omega
  have nr : 0 ≤ R := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < 440*m by omega)
    rw [Int.mul_zero]
    omega
  have opt : (R*R*X)*(R*R*X) ≤ 64000000*B*W := by
    apply rational_optimize B W _ hb hw
    intro D S hd hs
    have t := test R D S nr admiss hd hs
    rw [show S*(R*R*X) = R*R*S*X by ac_rfl]
    omega
  have sq := square_le (Int.le_of_lt hp) lower
  have fourth := square_le (Int.le_of_lt (Int.mul_pos hp hp)) sq
  have xx : 0 ≤ X*X := by
    by_cases hx : 0 ≤ X
    · exact Int.mul_nonneg hx hx
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  let C := 440*440*m*m
  have cc : 0 ≤ C*C := by
    have pos : 0 < C := Int.mul_pos (Int.mul_pos (by decide) hm) hm
    exact Int.le_of_lt (Int.mul_pos pos pos)
  calc
    _ = P*P*(P*P)*(X*X) := by ac_rfl
    _ ≤ (440*m*R)*(440*m*R)*((440*m*R)*(440*m*R))*(X*X) :=
      Int.mul_le_mul_of_nonneg_right fourth xx
    _ = C*C*((R*R*X)*(R*R*X)) := by unfold C; ac_rfl
    _ ≤ C*C*(64000000*B*W) := Int.mul_le_mul_of_nonneg_left opt cc
    _ = _ := by
      rw [show (64000000 : Int) = 8000*8000 from rfl]
      unfold C
      ac_rfl

end Minc
