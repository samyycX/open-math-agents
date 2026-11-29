import LastPairs45952
import Seeds45952

/-! Classification of repeated-prime supports in the half-order 45952 branch. -/
namespace E1052Row45952

open E1052ThickSetup E1052ThickFinish
open E1052ThickNonMersenne (weight)

private abbrev fixed (u : ℕ) : Finset ℕ :=
  {183809,u,59649589127497217,5704689200685129054721}

private theorem five_thin {p u : ℕ} (hp : 200000000 < p)
    (hu : u = 2757121 ∨ u = 1378561) (hne : p ∉ fixed u) :
    (∏ z ∈ insert p (fixed u), (1+5/(z:ℚ))) ≤ 2501/2500 := by
  have hpQ : (200000000:ℚ) ≤ p := by exact_mod_cast hp.le
  have hdiv : (5:ℚ)/(p:ℚ) ≤ 5/200000000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpQ
  rw [Finset.prod_insert hne]
  rcases hu with rfl | rfl <;> norm_num [fixed,Finset.prod_insert] <;> linarith

private theorem fixed_bound {p u : ℕ} (hp : 200000000 < p)
    (hu : u = 2757121 ∨ u = 1378561) (hne : p ∉ fixed u) :
    (∑ z ∈ insert p (fixed u), weight z/(z:ℚ)) ≤ weight 183809/(183809:ℚ) + weight u/(u:ℚ) +
      (27/20)/(200000000:ℚ)+(27/20)/(59649589127497217:ℚ)+(27/20)/(5704689200685129054721:ℚ) := by
  have hterm {z : ℕ} (hz : 0 < z) : weight z/(z:ℚ) ≤ (27/20)/(z:ℚ) :=
    div_le_div_of_nonneg_right (E1052ThickNonMersenne.weight_coarse hz) (by positivity)
  have hpQ : (200000000:ℚ) ≤ p := by exact_mod_cast hp.le
  have hpw := (hterm (z:=p) (by omega)).trans
    (div_le_div_of_nonneg_left (a:=(27/20:ℚ)) (by norm_num) (by norm_num) hpQ)
  have hf := hterm (z:=59649589127497217) (by decide)
  have hg := hterm (z:=5704689200685129054721) (by decide)
  rw [Finset.sum_insert hne]
  rcases hu with rfl | rfl <;> norm_num [fixed,Finset.sum_insert] <;> linarith

set_option maxHeartbeats 2000000 in
theorem classify_from_free
    (hclass : ∀ (T : Finset ℕ) (h : ℕ), 6 ≤ h → T.card+5=h → (∀ z ∈ T, z.Prime) →
      (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*((h:ℚ)+3))-1/226817-1/2721793 →
      (∑ z ∈ T, weight z/(z:ℚ)) ≤ 188/1000000 ∨
      ((∀ z ∈ T, z<20000 → z=6841) ∧ (∑ z ∈ T, weight z/(z:ℚ)) ≤ 19768/100000000) ∨
      (h=7 ∧ ∃ t ∈ ({25609,26029,27361,30781,35311} : Finset ℕ), T={6841,t}))
    {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n)
    (hThick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hres : padicValNat 2 n % (2*45952) = 45952)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S) :
    S.card=7 ∧ ∃ u p t : ℕ, (u=2757121 ∨ u=1378561) ∧ p.Prime ∧ 200000000<p ∧
      (t=27361 ∨ t=30781 ∨ (u=2757121 ∧ t=26029)) ∧
      S=({p,183809,u,59649589127497217,5704689200685129054721} : Finset ℕ) ∪ {6841,t} := by
  classical
  obtain ⟨u,hu,p,hp,hpL,hne,hK⟩ := HalfOrder45952.five_repeated_seeds hn hS
    (fun z hz => (hAdm z hz).1) h5 hSmall hres hF hG
  let K := insert p (fixed u)
  let T := S \ K
  change K ⊆ S at hK
  have hKcard : K.card = 5 := by
    dsimp [K]
    rw [Finset.card_insert_of_notMem hne]
    rcases hu with rfl|rfl <;> decide
  have h6 : 6 ≤ S.card := by
    by_contra! h
    have hle : S.card ≤ K.card := by rw [hKcard]; exact Nat.le_of_lt_succ h
    have heq := Finset.eq_of_subset_of_card_le hK hle
    rw [← heq] at hThick
    exact (not_lt_of_ge (five_thin hpL hu hne)) hThick
  obtain ⟨_,hraw⟩ := E1052ThickBudget.fat_budget S S.card (fun z hz => (hAdm z hz).2) hFat
  have h6q : (6:ℚ) ≤ S.card := by exact_mod_cast h6
  have hbudget : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*9) :=
    hraw.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [h6q]))
  have hf (z : ℕ) (hz : z ∈ S) : 4700 ≤ z := by
    by_contra! hl
    have hzq : (0:ℚ) < z := by exact_mod_cast ((hS z).mp hz).1.pos
    have hlt : (z:ℚ) ≤ 4700 := by exact_mod_cast hl.le
    have hs : 1/(z:ℚ) ≤ ∑ z ∈ S, 1/(z:ℚ) :=
      Finset.single_le_sum (f:=fun y : ℕ => 1/(y:ℚ)) (fun y _ => by positivity) hz
    have hbad := (one_div_le_one_div_of_le hzq hlt).trans (hs.trans hbudget)
    norm_num at hbad
  obtain ⟨D⟩ := physical_data hn hS hAdm hf h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
  have hR := Finset.sum_sdiff (f:=fun z : ℕ => 1/(z:ℚ)) hK
  change (∑ z ∈ T, 1/(z:ℚ)) + (∑ z ∈ K, 1/(z:ℚ)) = _ at hR
  have hKr : 1/(183809:ℚ)+1/(u:ℚ) ≤ ∑ z ∈ K, 1/(z:ℚ) := by
    dsimp [K]
    rw [Finset.sum_insert hne]
    have hpos : 0 ≤ (p:ℚ)⁻¹ := by positivity
    rcases hu with rfl|rfl <;> norm_num [fixed,Finset.sum_insert] <;> linarith only [hpos]
  have hcmp : 1/(226817:ℚ)+1/(2721793:ℚ) ≤ 1/(183809:ℚ)+1/(u:ℚ) := by
    rcases hu with rfl|rfl <;> norm_num
  have hTR : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*((S.card:ℚ)+3))-1/226817-1/2721793 := by
    linarith only [hR,hraw,hKr,hcmp]
  have hTcard : T.card+5 = S.card := by
    rw [← hKcard]
    exact Finset.card_sdiff_add_card_eq_card hK
  have hTW := hclass T S.card h6 hTcard (fun z hz => ((hS z).mp (Finset.mem_sdiff.mp hz).1).1) hTR
  have hKW := fixed_bound hpL hu hne
  change (∑ z ∈ K, weight z/(z:ℚ)) ≤ _ at hKW
  have hKn : weight 183809/(183809:ℚ)+weight u/(u:ℚ)+(27/20)/(200000000:ℚ)+
      (27/20)/(59649589127497217:ℚ)+(27/20)/(5704689200685129054721:ℚ) ≤ 78/100000000 := by
    rcases hu with rfl|rfl <;> decide +kernel
  have hW := Finset.sum_sdiff (f:=fun z : ℕ => weight z/(z:ℚ)) hK
  change (∑ z ∈ T, weight z/(z:ℚ)) + (∑ z ∈ K, weight z/(z:ℚ)) = _ at hW
  have finishCritical (hsmall : ∀ z ∈ T, z<20000 → z=6841)
      (hQ : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 19922/100000000) : False := by
    have ho (z : ℕ) (hz : z ∈ S) (he : z≠6841) : 20000 ≤ z := by
      by_contra! hl
      by_cases hk : z ∈ K
      · simp only [K,fixed,Finset.mem_insert,Finset.mem_singleton] at hk
        clear * - hk hpL hu hl
        omega
      · exact he (hsmall z (Finset.mem_sdiff.mpr ⟨hz,hk⟩) hl)
    have hf' (z : ℕ) (hz : z ∈ S) : 6841 ≤ z := by
      by_cases he : z=6841
      · exact he.ge
      · exact (by decide : 6841 ≤ 20000).trans (ho z hz he)
    have hB := branch_facts D .reserved hf' (fun z hz hc => ho z hz (hc.resolve_left (by simp)))
    have hC := repeated_factor_cap D 6841 (4/(2097*9)) (by decide) hf' hbudget (by norm_num)
    apply generic_finish hB D.kernel_pos D.balance ha hC hbudget hQ
    · norm_num [E1052ThickAggregation.terminalBound,E1052ThickMersenne.lower,
        E1052ThickMersenne.budgetReciprocal,E1052ThickMersenne.threshold]
    · exact flags_compatible D
    · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
  rcases hTW with hnormal | ⟨hsmall,hcrit⟩ | ⟨hseven,t,ht,hT⟩
  · exfalso
    have hQ : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 18878/100000000 := by linarith only [hnormal,hKW,hKn,hW]
    have h8 : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*8) := hbudget.trans (by norm_num)
    have hB := branch_facts D .high hf (fun z hz _ => hf z hz)
    have hC := repeated_factor_cap D 4700 (4/(2097*8)) (by decide) hf h8 (by norm_num)
    apply generic_finish hB D.kernel_pos D.balance ha hC h8 hQ
    · norm_num [E1052ThickAggregation.terminalBound,E1052ThickMersenne.lower,
        E1052ThickMersenne.budgetReciprocal,E1052ThickMersenne.threshold]
    · exact flags_compatible D
    · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
  · exact (finishCritical hsmall (by linarith only [hcrit,hKW,hKn,hW])).elim
  · have htL : t ∈ ([25609,26029,27361,30781,35311] : List ℕ) := by simpa using ht
    have ht20 : 20000 ≤ t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at htL
      clear * - htL
      omega
    have hneT : 6841 ≠ t := by clear * - ht20; omega
    have hnot : 6841 ∉ ({t}:Finset ℕ) := by simpa using hneT
    have hrec : 1/(183809:ℚ)+1/(u:ℚ)+1/(6841:ℚ)+1/(t:ℚ) ≤ 4/(2097*10) := by
      rw [hT] at hR
      simp only [Finset.sum_insert hnot, Finset.sum_singleton, Nat.cast_ofNat] at hR
      rw [hseven] at hraw
      norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at hraw
      linarith only [hR,hKr,hraw]
    rcases refine_exception u t hu.symm htL hrec with ⟨_,hwide⟩ | hfinal
    · exfalso
      apply finishCritical
      · intro z hz hlt
        rw [hT] at hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        clear * - hz ht20 hlt
        omega
      · rw [hT] at hW
        simp only [Finset.sum_insert hnot, Finset.sum_singleton, Nat.cast_ofNat] at hW
        linarith only [hW,hKW,hwide]
    · refine ⟨hseven,u,p,t,hu,hp,hpL,by clear * - hfinal; tauto,?_⟩
      change S=K ∪ {6841,t}
      rw [← hT,Finset.union_comm]
      exact (Finset.sdiff_union_of_subset hK).symm

end E1052Row45952
#print axioms E1052Row45952.classify_from_free
