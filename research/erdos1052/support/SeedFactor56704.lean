import Seeds56704

/-! The forced cofactor prime retains its original dyadic divisibility. -/
namespace HalfOrder56704
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
theorem five_seeds_with_factor {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (hsmall : ∀ z : ℕ, z.Prime → z ∣ n → z < 1899 →
      z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=19 ∨ z=31 ∨ z=223 ∨ z=991 ∨ z=1783)
    (hres : padicValNat 2 n % (2*56704) = 56704)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ 200000000 < p ∧ p ∣ 2^56704+1 ∧ ¬p ∣ namedProduct ∧
    p ∉ ({226817,2721793,59649589127497217,5704689200685129054721} : Finset ℕ) ∧ insert p ({226817,2721793,59649589127497217,5704689200685129054721} : Finset ℕ) ⊆ S := by
  have ha : 0 < padicValNat 2 n := by omega
  obtain ⟨p, hp, hm, hlarge, hd, hcop⟩ := extra_prime
  have repP := charge_repeats hn hS hmin h5 hp (by clear * - hlarge; omega) (by clear * - hlarge; omega)
    (seed_member hn ha hres hp (by clear * - hlarge; omega) hd) hm
  have seed_226817 := seed_member hn ha hres (by norm_num : Nat.Prime 226817) (by decide) (by decide +kernel)
  have rep_226817 := charge_repeats hn hS hmin h5 (by norm_num : Nat.Prime 226817) (by decide) (by decide) seed_226817 (by decide)
  have seed_2721793 := seed_member hn ha hres (by norm_num : Nat.Prime 2721793) (by decide) (by decide +kernel)
  have rep_2721793 := repeat_from_forbidden hn hS (by norm_num : Nat.Prime 2721793) (by decide) seed_2721793 (by decide : Nat.Prime 37) (by decide) (by decide) (fun hd => (by decide : ¬ (37 = 2 ∨ 37 = 3 ∨ 37 = 5 ∨ 37 = 7 ∨ 37 = 19 ∨ 37 = 31 ∨ 37 = 223 ∨ 37 = 991 ∨ 37 = 1783)) (hsmall 37 (by decide) hd (by decide)))
  refine ⟨p,hp,hm,hlarge,hd,hcop,?_,?_⟩
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · clear * - hlarge h; omega
    · clear * - hlarge h; omega
    · subst p; exact hcop (by decide +kernel)
    · subst p; exact hcop (by decide +kernel)
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨repP,rep_226817,rep_2721793,hF,hG⟩


end HalfOrder56704
#print axioms HalfOrder56704.five_seeds_with_factor
