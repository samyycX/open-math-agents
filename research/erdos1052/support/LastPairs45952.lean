import ForestAll9088

/-! At half-order 45952 the residual reciprocal and weighted estimates remove
two of the five cross-row exceptional supports. -/
namespace E1052Row45952
open E1052ThickNonMersenne (weight)

theorem refine_exception (u t : ℕ)
    (hu : u = 1378561 ∨ u = 2757121)
    (ht : t ∈ ([25609,26029,27361,30781,35311] : List ℕ))
    (hrec : 1/(183809:ℚ)+1/(u:ℚ)+1/(6841:ℚ)+1/(t:ℚ) ≤ 4/(2097*10)) :
    (t = 35311 ∧ (weight 183809/(183809:ℚ) + weight u/(u:ℚ) +
      weight 6841/(6841:ℚ) + weight t/(t:ℚ) + (27/20)/(200000000:ℚ) +
      (27/20)/(59649589127497217:ℚ) + (27/20)/(5704689200685129054721:ℚ)
        ≤ 19922/100000000)) ∨
    (t = 26029 ∧ u = 2757121) ∨ t = 27361 ∨ t = 30781 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases hu with rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    first | decide +kernel | norm_num at hrec
end E1052Row45952
#print axioms E1052Row45952.refine_exception
