import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
import Coefficients7552Checked

/-! Exponents of the two exceptional repeated primes at half-order 7552. The coefficient and finish are due to the 9088 forest and its credited predecessors. -/

namespace Exception7552
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open E1052ThickSetup E1052ThickFinish
open E1052ThickNonMersenne (weight)

open E1052ThickFiber (primeWeight scale wheel wheel_dvd_factorial)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem no_repeated_small_supplier {n b q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hb : b.Prime) (hb2 : b ≠ 2) (hbd : b ∣ n) (hbmin : b < 128)
    (hq : q.Prime) (hqd : q ∣ n) (hqb : q ≠ b)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcmin : c < 128)
    (hsrc : c ∣ b + 1) (hdup : c ∣ q ^ n.factorization q + 1) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hbout : b ∉ S := fun hh => (not_le_of_gt hbmin) (hmin _ hh)
  have he := simple_factorization hn.2.ne' hS hb hb2 hbd hbout
  have hbmem := Nat.mem_primeFactors.mpr ⟨hb, hbd, hn.2.ne'⟩
  have hqmem := Finset.mem_erase.mpr ⟨hqb, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have hfirst : c ∣ f b := by simpa [f, he, add_comm] using hsrc
  have hsecond : c ∣ ∏ x ∈ n.primeFactors.erase b, f x :=
    (by simpa only [f, add_comm] using hdup : c ∣ f q).trans (Finset.dvd_prod_of_mem f hqmem)
  have hsq : c ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hbmem]
    simpa [pow_two] using mul_dvd_mul hfirst hsecond
  have hcop : (c ^ 2).Coprime 2 :=
    (hc.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  have hcn : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  exact (not_le_of_gt hcmin) (hmin _ ((hS c).mpr ⟨hc, hc2, hcn⟩))

namespace RowA
private def K (v : ℕ) : Finset ℕ := {10321,211457,1102471169,v,59649589127497217,5704689200685129054721}
set_option maxHeartbeats 1700000 in
private theorem impossible {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card ≤ 7)

    (v : ℕ) (hv : v=53261521 ∨ v=799489 ∨ v=18433 ∨ v=19457) (hk : (K v) ⊆ S) : False := by
  classical
  have kc : (K v).card = 6 := by rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
  have h6 : 6 ≤ S.card := by simpa only [kc] using Finset.card_le_card hk
  obtain ⟨_,hr⟩ := E1052ThickBudget.fat_budget S S.card (fun z hz => (hAdm z hz).2) hFat
  have hb : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*9) := by
    apply hr.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have h : (6:ℚ) ≤ S.card := by exact_mod_cast h6
    linarith only [h]
  have subtree {z : ℕ} (hz : z ∈ S \ (K v)) : 11215 ≤ z := by
    have hne := Finset.mem_sdiff.mp hz
    have sc : S.card = 7 := by
      have ht : (K v) ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hk, fun he => hne.2 (he ▸ hne.1)⟩
      have := Finset.card_lt_card ht
      clear * - this kc hcard
      omega
    have zpos : 0 < (z:ℚ) := by exact_mod_cast ((hS z).mp hne.1).1.pos
    have hr7 : (∑ t ∈ S, 1/(t:ℚ)) ≤ 4/(2097*10) := by
      simpa only [sc,Nat.cast_ofNat,show (7:ℚ)+3=10 by norm_num] using hr
    have hsub : insert z (K v) ⊆ S := Finset.insert_subset hne.1 hk
    have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => 1/(t:ℚ)) hsub (fun t _ _ => by positivity)
    rw [Finset.sum_insert hne.2] at hu
    have hf : (1/10321:ℚ) + 1/211457 ≤ ∑ t ∈ (K v), 1/(t:ℚ) := by rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
    by_contra! hlow
    have hlo : (z:ℚ) ≤ 11215 := by exact_mod_cast hlow.le
    have inv := div_le_div_of_nonneg_left (a:=(1:ℚ)) (by norm_num) zpos hlo
    linarith only [hu,hf,inv,hr7]
  have floor (z : ℕ) (hz : z ∈ S) : 5000 ≤ z := by
    by_cases hgood : z ∈ (K v)
    · simp only [K,Finset.mem_insert,Finset.mem_singleton] at hgood
      clear * - hgood hv
      omega
    · exact (by decide : 5000 ≤ 11215).trans (subtree (Finset.mem_sdiff.mpr ⟨hz,hgood⟩))
  have hsmall : (∑ z ∈ S \ (K v), weight z/(z:ℚ)) ≤ 80/1000000 := by
    have h := Finset.card_sdiff_add_card_eq_card hk
    have hsize : (S \ (K v)).card ≤ 1 := by clear * - h kc hcard; omega
    rcases Nat.eq_zero_or_pos (S \ (K v)).card with he|he
    · rw [Finset.card_eq_zero.mp he,Finset.sum_empty]
      norm_num
    · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (S \ (K v)).card=1 by clear * - he hsize; omega)
      have mem : z ∈ S \ (K v) := by rw [hz]; simp
      have inS := (Finset.mem_sdiff.mp mem).1
      rw [hz,Finset.sum_singleton]
      exact free_term ((hS z).mp inS).1 (subtree mem) 
  have hW : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 188/1000000 := by
    have hs := Finset.sum_sdiff (f:=fun z : ℕ => weight z/(z:ℚ)) hk
    have hf : (∑ z ∈ (K v), weight z/(z:ℚ)) ≤ 108/1000000 := by rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
    rw [←hs]
    exact (add_le_add hsmall hf).trans (by norm_num)
  obtain ⟨D⟩ := physical_data hn hS hAdm (fun z hz => (by decide : 4700 ≤ 5000).trans (le_trans (by decide) (floor z hz))) h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
  have hbranch := branch_facts D .low floor (fun z hz _ => floor z hz)
  have hC := repeated_factor_cap D 5000 (4/(2097*9)) (by decide) floor hb (by norm_num)
  apply generic_finish hbranch D.kernel_pos D.balance ha hC hb hW
  · norm_num [E1052ThickAggregation.terminalBound, E1052ThickMersenne.lower,
      E1052ThickMersenne.budgetReciprocal, E1052ThickMersenne.threshold]
  · exact flags_compatible D
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound

set_option maxHeartbeats 2000000 in
theorem exponent_dvd {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card ≤ 7)

    (hpS : 10321 ∈ S) (hA : 211457 ∈ S) (hB : 1102471169 ∈ S)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S)
    : 512 ∣ n.factorization 10321 := by
  have prime : Nat.Prime 10321 := by norm_num
  have pn : 10321 ∣ n := (dvd_pow_self _ (by decide : 2≠0)).trans ((hS _).mp hpS).2.2
  have forbidden (y : ℕ) (hy : y.Prime) (hlo : y<1899)
      (bad : y≠2 ∧ y≠3 ∧ y≠5 ∧ y≠7 ∧ y≠19 ∧ y≠31 ∧ y≠223 ∧ y≠991 ∧ y≠1783) : ¬y∣n := by
    intro h
    rcases hSmall y hy h hlo with h|h|h|h|h|h|h|h|h <;> clear * - bad h <;> omega
  have ban (d y : ℕ) (hy : y.Prime) (h2 : y≠2) (hhh : ¬y∣n)
      (hd : y ∣ 10321^d+1) : n.factorization 10321 % (2*d) ≠ d :=
    fun he => hhh (component_dvd hn prime pn hy h2 (lift_odd_dvd he hd))
  have rule (x : ℕ) (hx : x=53261521 ∨ x=799489 ∨ x=18433 ∨ x=19457) (qS : x ∈ S) : False := by
    apply impossible hn hS hAdm hFat h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha hcard x hx
    · simp only [K,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hpS,hA,hB,qS,hF,hG⟩
  have b1 : n.factorization 10321 % 4 ≠ 2 := by
    intro he
    have pq : Nat.Prime 53261521 := by norm_num
    have qn := component_dvd hn prime pn pq (by decide)
      (lift_odd_dvd (d:=2) he (by decide +kernel : 53261521 ∣ 10321^2+1))
    apply rule 53261521 (by decide)
    exact repeat_from_forbidden hn hS pq (by decide) qn
      (q:=457) (by norm_num) (by decide) (by decide) (forbidden _ (by norm_num) (by decide) (by decide))
  have b4 : n.factorization 10321 % 32 ≠ 16 := by
    intro he
    have pq : Nat.Prime 799489 := by norm_num
    have qn := component_dvd hn prime pn pq (by decide)
      (lift_odd_dvd (d:=16) he (by decide +kernel : 799489 ∣ 10321^16+1))
    apply rule 799489 (by decide)
    by_contra hnS
    have eq1 := simple_factorization hn.2.ne' hS pq (by decide) qn hnS
    apply no_repeated_small_supplier hn hS (fun z hz => (hAdm z hz).1)
        (b:=19) (q:=799489) (c:=5) (by norm_num) (by decide) h19 (by decide) pq qn
        (by decide) (by norm_num) (by decide) (by decide) (by decide)
    rw [eq1,pow_one]
    decide
  have b6 : n.factorization 10321 % 128 ≠ 64 := by
    intro he
    have pq : Nat.Prime 18433 := by norm_num
    have qn := component_dvd hn prime pn pq (by decide)
      (lift_odd_dvd (d:=64) he (by decide +kernel : 18433 ∣ 10321^64+1))
    apply rule 18433 (by decide)
    exact repeat_from_forbidden hn hS pq (by decide) qn
      (q:=13) (by norm_num) (by decide) (by decide) (forbidden _ (by norm_num) (by decide) (by decide))
  have b8 : n.factorization 10321 % 512 ≠ 256 := by
    intro he
    have pq : Nat.Prime 19457 := by norm_num
    have qn := component_dvd hn prime pn pq (by decide)
      (lift_odd_dvd (d:=256) he (by decide +kernel : 19457 ∣ 10321^256+1))
    apply rule 19457 (by decide)
    exact repeat_from_forbidden hn hS pq (by decide) qn
      (q:=23) (by norm_num) (by decide) (by decide) (forbidden _ (by norm_num) (by decide) (by decide))
  have b0 := ban 1 13 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b2 := ban 4 17 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b3 := ban 8 577 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b5 := ban 32 769 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b7 := ban 128 257 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  clear * - b0 b1 b2 b3 b4 b5 b6 b7 b8
  omega

end RowA

namespace RowB
private def K : Finset ℕ := {6841,211457,1102471169,23399641,59649589127497217,5704689200685129054721}
set_option maxHeartbeats 1700000 in
private theorem impossible {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card ≤ 7)

    (hk : K ⊆ S) (ne25609 : 25609 ∉ S) (ne26029 : 26029 ∉ S) : False := by
  classical
  have kc : K.card = 6 := by decide +kernel
  have h6 : 6 ≤ S.card := by simpa only [kc] using Finset.card_le_card hk
  obtain ⟨_,hr⟩ := E1052ThickBudget.fat_budget S S.card (fun z hz => (hAdm z hz).2) hFat
  have hb : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*9) := by
    apply hr.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have h : (6:ℚ) ≤ S.card := by exact_mod_cast h6
    linarith only [h]
  have subtree {z : ℕ} (hz : z ∈ S \ K) : 25000 ≤ z := by
    have hne := Finset.mem_sdiff.mp hz
    have sc : S.card = 7 := by
      have ht : K ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hk, fun he => hne.2 (he ▸ hne.1)⟩
      have := Finset.card_lt_card ht
      clear * - this kc hcard
      omega
    have zpos : 0 < (z:ℚ) := by exact_mod_cast ((hS z).mp hne.1).1.pos
    have hr7 : (∑ t ∈ S, 1/(t:ℚ)) ≤ 4/(2097*10) := by
      simpa only [sc,Nat.cast_ofNat,show (7:ℚ)+3=10 by norm_num] using hr
    have hsub : insert z K ⊆ S := Finset.insert_subset hne.1 hk
    have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => 1/(t:ℚ)) hsub (fun t _ _ => by positivity)
    rw [Finset.sum_insert hne.2] at hu
    have hf : (1/6841:ℚ) + 1/211457 ≤ ∑ t ∈ K, 1/(t:ℚ) := by decide +kernel
    by_contra! hlow
    have hlo : (z:ℚ) ≤ 25000 := by exact_mod_cast hlow.le
    have inv := div_le_div_of_nonneg_left (a:=(1:ℚ)) (by norm_num) zpos hlo
    linarith only [hu,hf,inv,hr7]
  have floor (z : ℕ) (hz : z ∈ S) : 6841 ≤ z := by
    by_cases hgood : z ∈ K
    · simp only [K,Finset.mem_insert,Finset.mem_singleton] at hgood
      clear * - hgood
      omega
    · exact (by decide : 6841 ≤ 25000).trans (subtree (Finset.mem_sdiff.mpr ⟨hz,hgood⟩))
  have hsmall : (∑ z ∈ S \ K, weight z/(z:ℚ)) ≤ 3265/100000000 := by
    have h := Finset.card_sdiff_add_card_eq_card hk
    have hsize : (S \ K).card ≤ 1 := by clear * - h kc hcard; omega
    rcases Nat.eq_zero_or_pos (S \ K).card with he|he
    · rw [Finset.card_eq_zero.mp he,Finset.sum_empty]
      norm_num
    · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (S \ K).card=1 by clear * - he hsize; omega)
      have mem : z ∈ S \ K := by rw [hz]; simp
      have inS := (Finset.mem_sdiff.mp mem).1
      rw [hz,Finset.sum_singleton]
      exact free_term ((hS z).mp inS).1 (subtree mem) (fun h => ne25609 (h ▸ inS)) (fun h => ne26029 (h ▸ inS))
  have hW : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 19925/100000000 := by
    have hs := Finset.sum_sdiff (f:=fun z : ℕ => weight z/(z:ℚ)) hk
    have hf : (∑ z ∈ K, weight z/(z:ℚ)) ≤ 16660/100000000 := by decide +kernel
    rw [←hs]
    exact (add_le_add hsmall hf).trans (by norm_num)
  obtain ⟨D⟩ := physical_data hn hS hAdm (fun z hz => (by decide : 4700 ≤ 5000).trans (le_trans (by decide) (floor z hz))) h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
  have other (z : ℕ) (hz : z ∈ S) (hh : E1052ThickMersenne.Mode.reserved ≠ .reserved ∨ z ≠ 6841) : 20000 ≤ z := by
    by_cases hgood : z ∈ K
    · simp only [K,Finset.mem_insert,Finset.mem_singleton] at hgood
      have hn := hh.resolve_left (by simp)
      clear * - hn hgood
      omega
    · exact (by decide : 20000 ≤ 25000).trans (subtree (Finset.mem_sdiff.mpr ⟨hz,hgood⟩))
  have hbranch := branch_facts D .reserved floor other
  have hC := repeated_factor_cap D 6841 (4/(2097*9)) (by decide) floor hb (by norm_num)
  apply generic_finish hbranch D.kernel_pos D.balance ha hC hb hW
  · norm_num [E1052ThickAggregation.terminalBound, E1052ThickMersenne.lower,
      E1052ThickMersenne.budgetReciprocal, E1052ThickMersenne.threshold]
  · exact flags_compatible D
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound

set_option maxHeartbeats 2000000 in
theorem exponent_dvd {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card ≤ 7)

    (hpS : 6841 ∈ S) (hA : 211457 ∈ S) (hB : 1102471169 ∈ S)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S)
    (ne25609 : 25609 ∉ S) (ne26029 : 26029 ∉ S) : 128 ∣ n.factorization 6841 := by
  have prime : Nat.Prime 6841 := by norm_num
  have pn : 6841 ∣ n := (dvd_pow_self _ (by decide : 2≠0)).trans ((hS _).mp hpS).2.2
  have forbidden (y : ℕ) (hy : y.Prime) (hlo : y<1899)
      (bad : y≠2 ∧ y≠3 ∧ y≠5 ∧ y≠7 ∧ y≠19 ∧ y≠31 ∧ y≠223 ∧ y≠991 ∧ y≠1783) : ¬y∣n := by
    intro h
    rcases hSmall y hy h hlo with h|h|h|h|h|h|h|h|h <;> clear * - bad h <;> omega
  have ban (d y : ℕ) (hy : y.Prime) (h2 : y≠2) (hhh : ¬y∣n)
      (hd : y ∣ 6841^d+1) : n.factorization 6841 % (2*d) ≠ d :=
    fun he => hhh (component_dvd hn prime pn hy h2 (lift_odd_dvd he hd))
  have b1 : n.factorization 6841 % 4 ≠ 2 := by
    intro he
    have pq : Nat.Prime 23399641 := by norm_num
    have qn := component_dvd hn prime pn pq (by decide)
      (lift_odd_dvd (d:=2) he (by decide +kernel : 23399641 ∣ 6841^2+1))
    have qS := repeat_from_forbidden hn hS pq (by decide) qn
      (q:=79) (by norm_num) (by decide) (by decide) (forbidden _ (by norm_num) (by decide) (by decide))
    apply impossible hn hS hAdm hFat h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha hcard
    · simp only [K,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hpS,hA,hB,qS,hF,hG⟩
    · exact ne25609
    · exact ne26029
  have b0 := ban 1 11 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b2 := ban 4 89 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b3 := ban 8 17 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b4 := ban 16 97 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b5 := ban 32 577 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  have b6 := ban 64 257 (by norm_num) (by decide) (forbidden _ (by norm_num) (by decide) (by decide)) (by decide +kernel)
  clear * - b0 b1 b2 b3 b4 b5 b6
  omega

end RowB

end Exception7552

#print axioms Exception7552.RowA.exponent_dvd
#print axioms Exception7552.RowB.exponent_dvd
