import Classification56704
import SeedFactor56704

namespace E1052Row56704

open E1052ThickSetup E1052ThickFinish
open E1052ThickNonMersenne (weight)

private abbrev fixed : Finset ℕ := {226817, 2721793, 59649589127497217, 5704689200685129054721}

private theorem fixed_sum (u : ℕ) (hu : 200000000 < u) (hne : u ∉ fixed) :
    (∑ z ∈ insert u fixed, weight z / (z : ℚ)) ≤ 162 / 100000000 := by
  have hsmall : weight 226817 / (226817 : ℚ) = 1065089/951339450368 := by decide +kernel
  have hterm {z : ℕ} (hz : 0 < z) :
      weight z / (z : ℚ) ≤ (27/20)/(z : ℚ) :=
    div_le_div_of_nonneg_right (E1052ThickNonMersenne.weight_coarse hz) (by positivity)
  have huQ : (200000000:ℚ) ≤ u := by exact_mod_cast hu.le
  have haux : (27/20)/(u:ℚ) ≤ (27/20)/(200000000:ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) huQ
  rw [Finset.sum_insert hne]
  norm_num [fixed, Finset.sum_insert]
  have hupp := (hterm (z:=u) (by omega)).trans haux
  have h1 : weight 2721793/(2721793:ℚ) = 4/8165379 := by decide +kernel
  have h2 := hterm (z:=59649589127497217) (by decide)
  have h3 := hterm (z:=5704689200685129054721) (by decide)
  linarith

private theorem five_too_thin (u : ℕ) (hu : 200000000 < u) (hne : u ∉ fixed) :
    (∏ z ∈ insert u fixed, (1 + 5/(z:ℚ))) ≤ 2501 / 2500 := by
  have huQ : (200000000:ℚ) ≤ u := by exact_mod_cast hu.le
  have haux : (5:ℚ)/(u:ℚ) ≤ (5:ℚ)/200000000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) huQ
  rw [Finset.prod_insert hne]
  norm_num [fixed, Finset.prod_insert]
  linarith

set_option maxHeartbeats 1600000 in
theorem physical_classification
    {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (h20 : S.card ≤ 20)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hres : padicValNat 2 n % (2*56704) = 56704)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S) :
    ∃ u t : ℕ, u.Prime ∧ u % 3 = 2 ∧ 200000000 < u ∧ u ∣ 2^56704+1 ∧ u ∉ fixed ∧ t ∈ exceptional ∧
      S = {6841,t} ∪ insert u fixed := by
  classical
  obtain ⟨u,huPrime,hu3,hu,huDvd,_,hne,hK⟩ := HalfOrder56704.five_seeds_with_factor hn hS (fun z hz => (hAdm z hz).1) h5 hSmall hres hF hG
  change u ∉ fixed at hne
  change insert u fixed ⊆ S at hK
  let K := insert u fixed
  let T := S \ K
  have hKcard : K.card = 5 := by
    dsimp [K]
    rw [Finset.card_insert_of_notMem hne]
    decide
  have h6 : 6 ≤ S.card := by
    by_contra! h
    have hle : S.card ≤ K.card := by
      rw [hKcard]
      exact Nat.le_of_lt_succ h
    have heq : K = S := Finset.eq_of_subset_of_card_le hK hle
    rw [← heq] at hThick
    exact (not_lt_of_ge (five_too_thin u hu hne)) hThick
  obtain ⟨_, hraw⟩ := E1052ThickBudget.fat_budget S S.card (fun z hz => (hAdm z hz).2) hFat
  have h6q : (6:ℚ) ≤ S.card := by exact_mod_cast h6
  have hglobal : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4 / (2097 * 9) := by
    apply hraw.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [h6q]
  have hr : 226817 ∈ S := hK (by simp [fixed])
  have hf (z : ℕ) (hz : z ∈ S) : 4700 ≤ z := by
    by_cases he : z = 226817
    · subst z; decide
    have hzpos := (hS z).mp hz |>.1.pos
    have hzq : (0:ℚ) < z := by exact_mod_cast hzpos
    have hh := E1052ThickAggregation.erase_reciprocal_budget S _ hr hglobal
    have hs : 1/(z:ℚ) ≤ ∑ t ∈ S.erase 226817, 1/(t:ℚ) :=
      Finset.single_le_sum (f := fun t : ℕ => 1/(t:ℚ)) (fun t _ => by positivity) (Finset.mem_erase.mpr ⟨he, hz⟩)
    by_contra! hzlo
    have hlo : (z:ℚ) ≤ 4700 := by exact_mod_cast hzlo.le
    have hbad := (div_le_div_of_nonneg_left (a:=(1:ℚ)) (by norm_num) hzq hlo).trans (hs.trans hh)
    norm_num at hbad
  have hsum := Finset.sum_sdiff (f:=fun z : ℕ => 1/(z:ℚ)) hK
  have hKr : 1/(226817:ℚ) + 1/(2721793:ℚ) ≤ ∑ z ∈ K, 1/(z:ℚ) := by
    have hsub : ({226817,2721793} : Finset ℕ) ⊆ K := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> simp [K,fixed]
    calc
      _ = ∑ z ∈ ({226817,2721793} : Finset ℕ), 1/(z:ℚ) := by decide +kernel
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by positivity)
  have hTsum : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3)) - 1/226817 - 1/2721793 := by
    change (∑ z ∈ S \ insert u fixed, 1/(z:ℚ)) ≤ _
    change 1/(226817:ℚ) + 1/(2721793:ℚ) ≤ ∑ z ∈ insert u fixed, 1/(z:ℚ) at hKr
    linarith only [hsum, hKr, hraw]
  have hTcard : T.card + 5 = S.card := by
    rw [← hKcard]
    exact Finset.card_sdiff_add_card_eq_card hK
  have hTW := free_weight T S.card h6 hTcard (fun z hz =>
    ((hS z).mp (Finset.mem_sdiff.mp hz).1).1) hTsum
  have hFix := fixed_sum u hu hne
  have hsplit := Finset.sum_sdiff (f:=fun z : ℕ => weight z/(z:ℚ)) hK
  change (∑ z ∈ T, weight z/(z:ℚ)) + (∑ z ∈ K, weight z/(z:ℚ)) = _ at hsplit
  change (∑ z ∈ K, weight z/(z:ℚ)) ≤ _ at hFix
  obtain ⟨D⟩ := physical_data hn hS hAdm hf h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
  rcases hTW with hW | ⟨hsmall,hW⟩ | ⟨_,t,ht,hT⟩
  · exfalso
    have hGlobalHigh : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*8) := hglobal.trans (by norm_num)
    have hB := branch_facts D .high hf (fun z hz _ => hf z hz)
    have hC := repeated_factor_cap D 4700 (4/(2097*8)) (by decide) hf hGlobalHigh (by norm_num)
    have hQ : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 18962/100000000 := by linarith only [hsplit,hFix,hW]
    apply generic_finish hB D.kernel_pos D.balance ha hC hGlobalHigh hQ
    · norm_num [E1052ThickAggregation.terminalBound, E1052ThickMersenne.lower,
        E1052ThickMersenne.budgetReciprocal, E1052ThickMersenne.threshold]
    · exact flags_compatible D
    · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
  · exfalso
    have hOther (z : ℕ) (hz : z ∈ S) (he : z ≠ 6841) : 20000 ≤ z := by
      by_cases hzk : z ∈ K
      · change z ∈ insert u fixed at hzk
        simp only [Finset.mem_insert, Finset.mem_singleton,fixed] at hzk
        clear * - hzk hu
        omega
      · by_contra! hlt
        exact he (hsmall z (Finset.mem_sdiff.mpr ⟨hz,hzk⟩) hlt)
    have hf0 (z : ℕ) (hz : z ∈ S) : 6841 ≤ z := by
      by_cases he : z=6841
      · exact he.ge
      · exact (by decide : 6841 ≤ 20000).trans (hOther z hz he)
    have hB := branch_facts D .reserved hf0 (fun z hz hc => hOther z hz (hc.resolve_left (by simp)))
    have hC := repeated_factor_cap D 6841 (4/(2097*9)) (by decide) hf0 hglobal (by norm_num)
    have hQ : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 19930/100000000 := by linarith only [hsplit,hFix,hW]
    apply generic_finish hB D.kernel_pos D.balance ha hC hglobal hQ
    · norm_num [E1052ThickAggregation.terminalBound, E1052ThickMersenne.lower,
        E1052ThickMersenne.budgetReciprocal, E1052ThickMersenne.threshold]
    · exact flags_compatible D
    · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
  · refine ⟨u,t,huPrime,hu3,hu,huDvd,hne,ht,?_⟩
    rw [← hT]
    exact (Finset.sdiff_union_of_subset hK).symm

end E1052Row56704

#print axioms E1052Row56704.physical_classification
