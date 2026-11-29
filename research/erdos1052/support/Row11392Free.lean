import Forest11392

/-!
# The remaining repeated-prime contribution at half-order 11392

The seven-member case uses a separate estimate for the prime 6841.
`triple_from_large` is the coefficient test from the existing forest proof.
-/

namespace E1052Row11392
open E1052ThickFiber E1052ThickNonMersenne

private def trivialRange (z : ℕ) : Bool :=
  decide (6000 ≤ z ∧ (z < 44196 ∨ 47000 ≤ z)) &&
    !(z%3 == 1 && allowed (2*z-1) && allowed (4*z-3))

private def entry (z : ℕ) : Bool :=
  if z < 5200 || z % 2 == 0 || z.gcd wheel != 1 || trivialRange z then true else
  let v := primeWeight z
  (decide (z > 8100 ∨ v * 1000000 ≤ 167 * scale * z)) &&
  (decide (z < 5924 ∨ z = 6841 ∨ v * 1000000 ≤ scale * (1075000 + 3*z))) &&
  (decide (z < 44196 ∨ v * 10000000 ≤ 213 * scale * z))

private def block (k : ℕ) : Bool :=
  (List.range 1000).all (fun j => entry (1000*k+j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem blocks : ∀ k : Fin 100, block k = true := by decide +kernel

private theorem local_info {z : ℕ} (hp : z.Prime) (hz : 5200 ≤ z) (hu : z < 100000) :
    (z > 8100 ∨ primeWeight z * 1000000 ≤ 167 * scale * z) ∧
    (z < 5924 ∨ z = 6841 ∨ primeWeight z * 1000000 ≤ scale * (1075000 + 3*z)) ∧
    (z < 44196 ∨ primeWeight z * 10000000 ≤ 213 * scale * z) := by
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
    have hrg : 6000 ≤ z ∧ (z < 44196 ∨ 47000 ≤ z) := of_decide_eq_true gate.1
    have hw : primeWeight z ≤ scale := by
      by_contra! hbad
      obtain ⟨h3,h2,h4⟩ := triple_from_large (by omega) (by omega) hbad
      have hx := gate.2
      simp [h3,h2,h4] at hx
    unfold scale at *
    omega
  · have ht' : trivialRange z = false := Bool.eq_false_iff.mpr ht
    simpa [entry, Nat.not_lt.mpr hz, show z%2 ≠ 0 by omega, hcop, ht', and_assoc] using hj

private theorem small_value (z : ℕ) (hz : z < 100000) :
    weight z = (primeWeight z : ℚ) / scale := by
  simp [weight,show z ≤ 2000000 by omega]

theorem term_one {z : ℕ} (hp : z.Prime) (hz : 5200 ≤ z)
    (hc : weight z ≤ 27/20) : weight z/(z:ℚ) ≤ 167/1000000 := by
  have zp : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zp).mpr
  by_cases h : 8100 < z
  · have hq : (8100:ℚ) < z := by exact_mod_cast h
    linarith
  have hu : z < 100000 := by omega
  have hk := ((local_info hp hz hu).1.resolve_left h)
  have hh : (primeWeight z:ℚ)*1000000 ≤ 167*(scale:ℚ)*z := by exact_mod_cast hk
  rw [small_value z hu]; norm_num [scale] at hh ⊢ <;> linarith

theorem term_affine {z : ℕ} (hp : z.Prime) (hz : 5924 ≤ z) (hn : z ≠ 6841)
    (hc : weight z ≤ 27/20) : weight z/(z:ℚ) ≤ (43/40)*(1/(z:ℚ)) + 3/1000000 := by
  have zp : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zp).mpr
  rw [add_mul, mul_assoc, one_div_mul_cancel zp.ne', mul_one]
  by_cases h : z < 100000
  · have hk := (((local_info hp (by omega) h).2.1.resolve_left (by omega)).resolve_left hn)
    have hh : (primeWeight z:ℚ)*1000000 ≤ (scale:ℚ)*(1075000+3*z) := by exact_mod_cast hk
    rw [small_value z h]; norm_num [scale] at hh ⊢ <;> linarith
  · have hq : (100000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt h)
    linarith

theorem term_large {z : ℕ} (hp : z.Prime) (hz : 44196 ≤ z)
    (hc : weight z ≤ 27/20) : weight z/(z:ℚ) ≤ 213/10000000 := by
  have zp : 0 < (z:ℚ) := by exact_mod_cast hp.pos
  apply (div_le_iff₀ zp).mpr
  by_cases h : z < 100000
  · have hk := ((local_info hp (by omega) h).2.2.resolve_left (by omega))
    have hh : (primeWeight z:ℚ)*10000000 ≤ 213*(scale:ℚ)*z := by exact_mod_cast hk
    rw [small_value z h]; norm_num [scale] at hh ⊢ <;> linarith
  · have hq : (100000:ℚ) ≤ z := by exact_mod_cast (Nat.le_of_not_gt h)
    linarith

theorem term_reserved : weight 6841 / (6841:ℚ) ≤ 1666/10000000 := by decide +kernel

end E1052Row11392
namespace E1052Row11392
open E1052ThickNonMersenne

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

theorem free_weight (T : Finset ℕ) (h : ℕ) (hh : 6 ≤ h) (hu : h ≤ 20)
    (hc : T.card+5=h) (hp : ∀ z ∈ T, z.Prime ∧ 5200 ≤ z)
    (hb : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*((h:ℚ)+3))-1/45569) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ 188/1000000 := by
  classical
  have primes := fun z hz => (hp z hz).1
  by_cases h6 : h=6
  · have hcard : T.card=1 := by omega
    have hx := sum_uniform T (167/1000000) (fun z hz =>
      term_one (primes z hz) (hp z hz).2 (weight_coarse (primes z hz).pos))
    rw [hcard] at hx
    norm_num at hx ⊢
    linarith
  by_cases h9 : 9 ≤ h
  · have hq : (9:ℚ) ≤ h := by exact_mod_cast h9
    have ha : (4:ℚ)/(2097*((h:ℚ)+3)) ≤ 4/(2097*12) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hx := coarse_sum T primes
    linarith
  have h78 : h=7 ∨ h=8 := by omega
  have hB7 : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*10)-1/45569 := by
    rcases h78 with rfl | rfl <;> norm_num at hb ⊢ <;> linarith
  by_cases hres : 6841 ∈ T
  · let U := T.erase 6841
    have hsu : (∑ z ∈ U, 1/(z:ℚ)) + 1/(6841:ℚ) = ∑ z ∈ T, 1/(z:ℚ) :=
      Finset.sum_erase_add T _ hres
    have hsw : (∑ z ∈ U, weight z/(z:ℚ)) + weight 6841/(6841:ℚ) =
        ∑ z ∈ T, weight z/(z:ℚ) := Finset.sum_erase_add T _ hres
    have hs := term_reserved
    rcases h78 with rfl | rfl
    · have hcard : U.card = 1 := by
        dsimp [U]
        rw [Finset.card_erase_of_mem hres]
        omega
      have hzfloor {z : ℕ} (hz : z ∈ U) : 44196 ≤ z := by
        by_contra! hlt
        have hpz := (primes z (Finset.mem_of_mem_erase hz)).pos
        have hle : (z:ℚ) ≤ 44195 := by exact_mod_cast (show z ≤ 44195 by omega)
        have hlow := one_div_le_one_div_of_le (show 0 < (z:ℚ) by exact_mod_cast hpz) hle
        have hsingle := single_recip hz
        linarith
      have hx := sum_uniform U (213/10000000) (fun z hz => term_large
        (primes z (Finset.mem_of_mem_erase hz)) (hzfloor hz)
        (weight_coarse (primes z (Finset.mem_of_mem_erase hz)).pos))
      rw [hcard] at hx
      norm_num at hx
      linarith
    · have hx := coarse_sum U (fun z hz => primes z (Finset.mem_of_mem_erase hz))
      norm_num only [Nat.cast_ofNat] at hb
      linarith
  · have hzfloor {z : ℕ} (hz : z ∈ T) : 5924 ≤ z := by
      by_contra! hl
      have hle : (z:ℚ) ≤ 5923 := by exact_mod_cast (show z ≤ 5923 by omega)
      have hlo := one_div_le_one_div_of_le (show 0 < (z:ℚ) by exact_mod_cast (primes z hz).pos) hle
      have hsingle := single_recip hz
      linarith
    have hsum : (∑ z ∈ T, weight z/(z:ℚ)) ≤
        (43/40)*(∑ z ∈ T, 1/(z:ℚ)) + T.card*(3/1000000) := by
      calc
        _ ≤ ∑ z ∈ T, ((43/40)*(1/(z:ℚ)) + 3/1000000) := by
          apply Finset.sum_le_sum
          intro z hz
          apply term_affine (primes z hz) (hzfloor hz) _ (weight_coarse (primes z hz).pos)
          rintro rfl
          exact hres hz
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp
    rcases h78 with rfl | rfl
    · have ht : T.card = 2 := by omega
      rw [ht] at hsum
      norm_num at hsum hb
      linarith
    · have ht : T.card = 3 := by omega
      rw [ht] at hsum
      norm_num at hsum hb
      linarith

end E1052Row11392
