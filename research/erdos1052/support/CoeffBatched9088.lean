import ForestAll9088

/-! Pointwise dyadic weight bounds for the half-order 9088 support. -/
namespace E1052Row9088
open E1052ThickFiber E1052ThickNonMersenne

private abbrev b0 (z v : ℕ) : Prop := z < 4741 ∨ v * 100000000 ≤ scale * (0+18400*z)
private abbrev b1 (z v : ℕ) : Prop := z < 6126 ∨ z = 6841 ∨ v * 100000000 ≤ scale * (107500000+300*z)
private abbrev b2 (z v : ℕ) : Prop := z < 5422 ∨ z = 6841 ∨ z = 10321 ∨ z = 15391 ∨ z = 35311 ∨ v * 100000000 ≤ scale * (99000000+350*z)
private abbrev b3 (z v : ℕ) : Prop := z < 26139 ∨ v * 100000000 ≤ scale * (0+3259*z)
private abbrev b4 (z v : ℕ) : Prop := z < 11423 ∨ v * 100000000 ≤ scale * (0+7600*z)
private abbrev b5 (z v : ℕ) : Prop := z < 8371 ∨ v * 100000000 ≤ scale * (0+10800*z)
private abbrev b6 (z v : ℕ) : Prop := z < 6406 ∨ z = 6841 ∨ v * 100000000 ≤ scale * (0+12400*z)
private abbrev pass (z v : ℕ) : Prop := b0 z v ∧ b1 z v ∧ b2 z v ∧ b3 z v ∧ b4 z v ∧ b5 z v ∧ b6 z v

private def trivialRange (z : ℕ) : Bool := decide (5777 ≤ z ∧ pass z scale) &&
  !(z%3 == 1 && allowed (2*z-1) && allowed (4*z-3))
private def entry (z : ℕ) : Bool :=
  if z < 4700 || z%2==0 || z.gcd wheel != 1 || trivialRange z then true else decide (pass z (primeWeight z))
private def block (k : ℕ) : Bool :=
  (List.range 1000).all (fun j => entry (1000*k+j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check0 : ∀ i : Fin 10, block (0+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check1 : ∀ i : Fin 10, block (10+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check2 : ∀ i : Fin 10, block (20+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check3 : ∀ i : Fin 10, block (30+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check4 : ∀ i : Fin 10, block (40+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check5 : ∀ i : Fin 10, block (50+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check6 : ∀ i : Fin 10, block (60+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check7 : ∀ i : Fin 10, block (70+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check8 : ∀ i : Fin 10, block (80+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check9 : ∀ i : Fin 10, block (90+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem check10 : ∀ i : Fin 10, block (100+i) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem blocks (k : Fin 110) : block k = true := by
  let i : Fin 10 := ⟨k%10, Nat.mod_lt _ (by decide)⟩
  have hi : i.val = k.val % 10 := rfl
  have h : k.val / 10 < 11 := by omega
  interval_cases d : k.val/10
  · have e : k.val = 0 + i.val := by omega
    exact e ▸ check0 i
  · have e : k.val = 10 + i.val := by omega
    exact e ▸ check1 i
  · have e : k.val = 20 + i.val := by omega
    exact e ▸ check2 i
  · have e : k.val = 30 + i.val := by omega
    exact e ▸ check3 i
  · have e : k.val = 40 + i.val := by omega
    exact e ▸ check4 i
  · have e : k.val = 50 + i.val := by omega
    exact e ▸ check5 i
  · have e : k.val = 60 + i.val := by omega
    exact e ▸ check6 i
  · have e : k.val = 70 + i.val := by omega
    exact e ▸ check7 i
  · have e : k.val = 80 + i.val := by omega
    exact e ▸ check8 i
  · have e : k.val = 90 + i.val := by omega
    exact e ▸ check9 i
  · have e : k.val = 100 + i.val := by omega
    exact e ▸ check10 i

private theorem local_info {z : ℕ} (hp : z.Prime) (hz : 4700 ≤ z) (hu : z < 110000) : pass z (primeWeight z) := by
  have hblock := blocks ⟨z/1000, by omega⟩
  have hj := List.all_eq_true.mp hblock (z%1000) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 1000 * (z / 1000) + z % 1000 = z := by omega
  change entry (1000 * (z / 1000) + z % 1000) = true at hj
  rw [he] at hj
  have hcop : z.gcd wheel = 1 := hp.coprime_iff_not_dvd.mpr fun hd =>
    (by omega : ¬z ≤ 2000) (hp.dvd_factorial.mp (hd.trans wheel_dvd_factorial))
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases ht : trivialRange z = true
  · have gate := ht
    simp only [trivialRange, Bool.and_eq_true] at gate
    have hrg : 5777 ≤ z ∧ pass z scale := of_decide_eq_true gate.1
    have hw : primeWeight z ≤ scale := by
      by_contra! hbad
      obtain ⟨h3,h2,h4⟩ := triple_from_large (by omega) (by omega) hbad
      have hx := gate.2
      simp [h3,h2,h4] at hx
    rcases hrg with ⟨_,hb⟩
    dsimp [pass,b0,b1,b2,b3,b4,b5,b6,scale] at hb ⊢
    unfold scale at hw
    omega
  · have ht' : trivialRange z = false := Bool.eq_false_iff.mpr ht
    simpa [entry, pass,b0,b1,b2,b3,b4,b5,b6, Nat.not_lt.mpr hz, show z%2 ≠ 0 by omega, hcop, ht', and_assoc] using hj

private theorem small_value (z : ℕ) (hz : z < 110000) :
    weight z = (primeWeight z : ℚ) / scale := by
  simp [weight,show z ≤ 2000000 by omega]

theorem term_one {z : ℕ} (hp : z.Prime) (hz : 4741 ≤ z) :
    weight z/(z:ℚ) ≤ (0/100000000)*(1/(z:ℚ)) + 18400/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).1
    dsimp [b0] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (0+18400*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(0+18400*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem term_affine {z : ℕ} (hp : z.Prime) (hz : 6126 ≤ z) (ne6841 : z ≠ 6841) :
    weight z/(z:ℚ) ≤ (107500000/100000000)*(1/(z:ℚ)) + 300/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).2.1
    dsimp [b1] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (107500000+300*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(107500000+300*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem term_clean {z : ℕ} (hp : z.Prime) (hz : 5422 ≤ z) (ne6841 : z ≠ 6841) (ne10321 : z ≠ 10321) (ne15391 : z ≠ 15391) (ne35311 : z ≠ 35311) :
    weight z/(z:ℚ) ≤ (99000000/100000000)*(1/(z:ℚ)) + 350/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).2.2.1
    dsimp [b2] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (99000000+350*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(99000000+350*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem term_large {z : ℕ} (hp : z.Prime) (hz : 26139 ≤ z) :
    weight z/(z:ℚ) ≤ (0/100000000)*(1/(z:ℚ)) + 3259/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).2.2.2.1
    dsimp [b3] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (0+3259*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(0+3259*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem term_middle {z : ℕ} (hp : z.Prime) (hz : 11423 ≤ z) :
    weight z/(z:ℚ) ≤ (0/100000000)*(1/(z:ℚ)) + 7600/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).2.2.2.2.1
    dsimp [b4] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (0+7600*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(0+7600*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem term_early {z : ℕ} (hp : z.Prime) (hz : 8371 ≤ z) :
    weight z/(z:ℚ) ≤ (0/100000000)*(1/(z:ℚ)) + 10800/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).2.2.2.2.2.1
    dsimp [b5] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (0+10800*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(0+10800*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem term_last {z : ℕ} (hp : z.Prime) (hz : 6406 ≤ z) (ne6841 : z ≠ 6841) :
    weight z/(z:ℚ) ≤ (0/100000000)*(1/(z:ℚ)) + 12400/100000000 := by
  have zpos : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zpos).mpr
  rw [add_mul,mul_assoc,one_div_mul_cancel zpos.ne',mul_one]
  by_cases hu : z < 110000
  · have hh := (local_info hp (by omega) hu).2.2.2.2.2.2
    dsimp [b6] at hh
    have hk : primeWeight z * 100000000 ≤ scale * (0+12400*z) := by omega
    have hq : (primeWeight z : ℚ) * 100000000 ≤ (scale:ℚ)*(0+12400*z) := by exact_mod_cast hk
    rw [small_value z hu]
    norm_num [scale] at hq ⊢ <;> linarith
  · have hq : (110000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt hu)
    have hc := weight_coarse hp.pos
    linarith

theorem t6841 : weight 6841/(6841:ℚ) ≤ 16653/100000000 := by decide +kernel
theorem t10321 : weight 10321/(10321:ℚ) ≤ 10707/100000000 := by decide +kernel
theorem t15391 : weight 15391/(15391:ℚ) ≤ 7148/100000000 := by decide +kernel
theorem t35311 : weight 35311/(35311:ℚ) ≤ 3160/100000000 := by decide +kernel
theorem coarse_sum (T : Finset ℕ) (hp : ∀ z ∈ T, z.Prime) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ (27/20) * (∑ z ∈ T, 1/(z:ℚ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (weight_coarse (hp z hz).pos) (by positivity)

theorem single_recip {T : Finset ℕ} {z : ℕ} (hz : z ∈ T) :
    1/(z:ℚ) ≤ ∑ y ∈ T, 1/(y:ℚ) :=
  Finset.single_le_sum (f := fun y : ℕ => 1/(y:ℚ)) (fun y _ => div_nonneg (by norm_num) (Nat.cast_nonneg y)) hz

theorem sum_uniform (T : Finset ℕ) (b : ℚ)
    (hp : ∀ z ∈ T, weight z/(z:ℚ) ≤ b) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ T.card*b := by
  exact (Finset.sum_le_sum hp).trans_eq (by simp)


end E1052Row9088

#print axioms E1052Row9088.term_large
