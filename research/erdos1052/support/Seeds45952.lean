import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Five repeated seeds in the half-order 45952 branch of the unitary-perfect-number problem. -/

namespace HalfOrder45952

def namedProduct : ℕ := 183809 * 2757121 * 59649589127497217 * 5704689200685129054721

def residual : ℕ := (2 ^ 45952 + 1) / namedProduct

private theorem charged_factor (m : ℕ) (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl p, hm⟩
  | mul a b ia ib =>
    have h : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at hm
      by_contra! hn
      have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
      have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases x : a % 3 <;> interval_cases y : b % 3 <;> simp_all
    rcases h with ha | hb
    · obtain ⟨p, hp, hd, hr⟩ := ia ha
      exact ⟨p, hp, hd.trans (dvd_mul_right a b), hr⟩
    · obtain ⟨p, hp, hd, hr⟩ := ib hb
      exact ⟨p, hp, hd.trans (dvd_mul_left b a), hr⟩

private theorem seed_eq : 2 ^ 45952 + 1 = namedProduct * residual := by decide +kernel

private theorem residual_coprime : residual.Coprime namedProduct := by decide +kernel

private theorem binary_order_cases {q m : ℕ} (hq : q.Prime)
    (hdiv : m ∣ q * 256) (hnot : ¬ m ∣ q * 128) : m = 256 ∨ m = q * 256 := by
  have last {s : ℕ} (hs : s ∣ 256) (hn : ¬ s ∣ 128) : s = 256 := by
    have h : (256 : ℕ).divisors.filter (fun i => ¬ i ∣ 128) ⊆ {256} := by decide +kernel
    exact Finset.mem_singleton.mp (h (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hs, by decide⟩, hn⟩))
  by_cases hd : q ∣ m
  · obtain ⟨s, rfl⟩ := hd
    have hs := Nat.dvd_of_mul_dvd_mul_left hq.pos hdiv
    have hn : ¬ s ∣ 128 := fun t => hnot (Nat.mul_dvd_mul_left q t)
    exact Or.inr (congrArg (q * ·) (last hs hn))
  · have hcop : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hd).symm
    have hs : m ∣ 256 := hcop.dvd_of_dvd_mul_left hdiv
    exact Or.inl (last hs (fun t => hnot (t.trans (dvd_mul_left 128 q))))

private def interval_test (i : ℕ) : Bool :=
  (List.range 100).all fun j =>
    let k := 100*i+j
    decide (k = 0 ∨ ¬ (91904*k+1) ∣ residual)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem all_blocks : ∀ i : Fin 22, interval_test i = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem large_factor {p : ℕ} (hp : p.Prime) (hd : p ∣ residual) : 200000000 < p := by
  have hpn : p ∣ 2 ^ 45952 + 1 := seed_eq ▸ hd.trans (dvd_mul_left residual namedProduct)
  have hcop : p.Coprime (2 ^ 256 - 1) :=
    Nat.Coprime.coprime_dvd_left hd (by decide +kernel : residual.Coprime (2 ^ 256 - 1))
  have hp2 : 2 < p := by
    have hodd : ¬ 2 ∣ residual := by decide +kernel
    have hle := hp.two_le
    by_contra! h
    exact hodd (by simpa [show p = 2 by omega] using hd)
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hneg : (2 : ZMod p) ^ 45952 = -1 := by
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hcast
    linear_combination hcast
  have hpow : (2 : ZMod p) ^ 91904 = 1 := by
    rw [show (91904 : ℕ) = 45952 * 2 by decide, pow_mul, hneg]; norm_num
  have hnot : ¬ orderOf (2 : ZMod p) ∣ 45952 := by
    rw [orderOf_dvd_iff_pow_eq_one, hneg]
    intro ha
    apply h2
    linear_combination -ha
  have he : orderOf (2 : ZMod p) = 91904 := by
    have hdiv := orderOf_dvd_of_pow_eq_one hpow
    have hdis := binary_order_cases (q:=359) (m:=orderOf (2 : ZMod p)) (by decide) hdiv hnot
    rcases hdis with h256 | hfull
    · have hz : (2 : ZMod p) ^ 256 = 1 := by rw [← h256]; exact pow_orderOf_eq_one _
      have hdv : p ∣ 2 ^ 256 - 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 256)]
        rw [Nat.cast_pow, Nat.cast_two, Nat.cast_one]
        exact sub_eq_zero.mpr hz
      exact False.elim (hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdv))
    · exact hfull
  have hmod := ZMod.orderOf_dvd_card_sub_one h2
  rw [he] at hmod
  obtain ⟨k, hk⟩ := hmod
  by_contra! hs
  have hklo : 0 < k := by omega
  have hkhi : k < 2177 := by omega
  obtain hz := all_blocks ⟨k/100, by omega⟩
  have check := List.all_eq_true.mp hz (k%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change decide (100*(k/100)+k%100=0 ∨ ¬(91904*(100*(k/100)+k%100)+1) ∣ residual) = true at check
  rw [show 100*(k/100)+k%100=k by omega] at check
  exact ((of_decide_eq_true check).resolve_left (by omega)) (by simpa [show 91904*k+1=p by omega] using hd)

theorem extra_prime : ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ 200000000 < p ∧
    p ∣ 2 ^ 45952 + 1 ∧ ¬ p ∣ namedProduct := by
  obtain ⟨p, hp, hd, hm⟩ := charged_factor residual (by decide +kernel)
  have hc := residual_coprime.coprime_dvd_left hd
  refine ⟨p, hp, hm, large_factor hp hd, seed_eq ▸ hd.trans (dvd_mul_left residual namedProduct), ?_⟩
  intro h
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) h)



open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)


private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
theorem five_repeated_seeds {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (hsmall : ∀ z : ℕ, z.Prime → z ∣ n → z < 1899 →
      z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=19 ∨ z=31 ∨ z=223 ∨ z=991 ∨ z=1783)
    (hres : padicValNat 2 n % (2*45952) = 45952)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S) :
    ∃ u : ℕ, (u = 2757121 ∨ u = 1378561) ∧ ∃ p : ℕ, p.Prime ∧ 200000000 < p ∧
    p ∉ ({183809,u,59649589127497217,5704689200685129054721} : Finset ℕ) ∧ insert p ({183809,u,59649589127497217,5704689200685129054721} : Finset ℕ) ⊆ S := by
  have ha : 0 < padicValNat 2 n := by omega
  obtain ⟨p, hp, hm, hlarge, hd, hcop⟩ := extra_prime
  have repP := charge_repeats hn hS hmin h5 hp (by clear * - hlarge; omega) (by clear * - hlarge; omega)
    (seed_member hn ha hres hp (by clear * - hlarge; omega) hd) hm
  have seed_183809 := seed_member hn ha hres (by norm_num : Nat.Prime 183809) (by decide) (by decide +kernel)
  have rep_183809 := repeat_from_forbidden hn hS (by norm_num : Nat.Prime 183809) (by decide) seed_183809 (by decide : Nat.Prime 11) (by decide) (by decide) (fun hd => (by decide : ¬ (11 = 2 ∨ 11 = 3 ∨ 11 = 5 ∨ 11 = 7 ∨ 11 = 19 ∨ 11 = 31 ∨ 11 = 223 ∨ 11 = 991 ∨ 11 = 1783)) (hsmall 11 (by decide) hd (by decide)))
  have pick : ∃ u ∈ S, u = 2757121 ∨ u = 1378561 := by
    by_cases h : 2757121 ∈ S
    · exact ⟨_, h, Or.inl rfl⟩
    have q : Nat.Prime 2757121 := by norm_num
    have b : Nat.Prime 1378561 := by norm_num
    have hq := seed_member hn ha hres q (by decide) (by decide +kernel)
    have e := simple_factorization hn.2.ne' hS q (by decide) hq h
    have hb := component_dvd hn q hq b (by decide) (by rw [e]; decide)
    have hbS := repeat_from_forbidden hn hS b (by decide) hb (by decide : Nat.Prime 479) (by decide) (by decide) (fun hd => (by decide : ¬ (479 = 2 ∨ 479 = 3 ∨ 479 = 5 ∨ 479 = 7 ∨ 479 = 19 ∨ 479 = 31 ∨ 479 = 223 ∨ 479 = 991 ∨ 479 = 1783)) (hsmall 479 (by decide) hd (by decide)))
    exact ⟨_, hbS, Or.inr rfl⟩
  obtain ⟨u, rep_2757121, hu⟩ := pick
  refine ⟨u, hu, ?_⟩
  refine ⟨p,hp,hlarge,?_,?_⟩
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · clear * - hlarge h; omega
    · clear * - hlarge h hu; rcases hu with rfl | rfl <;> omega
    · subst p; exact hcop (by decide +kernel)
    · subst p; exact hcop (by decide +kernel)
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨repP,rep_183809,rep_2757121,hF,hG⟩

end HalfOrder45952

#print axioms HalfOrder45952.five_repeated_seeds
