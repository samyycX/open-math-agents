import Forbidden27361

/-! A repeated 27361 cannot appear as the simple supplier of 13681. -/
namespace E1052Avoid27361Finish

open E1052ThickSetup
open E1052Avoid27361NonMersenne (weight)

def row (r v : ℕ) : Prop :=
  (r=226817 ∧ v=2721793) ∨ (r=183809 ∧ v=2757121) ∨ (r=183809 ∧ v=1378561)

private abbrev named (r v : ℕ) : Finset ℕ :=
  {6841,27361,r,v,59649589127497217,5704689200685129054721}

private theorem numeric {r v : ℕ} (hrv : row r v) :
    (∑ z ∈ named r v, weight z/(z:ℚ)) ≤ 180/1000000 ∧
    (∑ z ∈ named r v, 1/(z:ℚ)) ≤ 200/1000000 := by
  rcases hrv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem pair_27361_false {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) {r v u : ℕ} (hrv : row r v) (hu : 200000000 < u)
    (hne : u ∉ ({r,v,59649589127497217,5704689200685129054721} : Finset ℕ))
    (hshape : S = {6841,27361} ∪ insert u {r,v,59649589127497217,5704689200685129054721}) :
    False := by
  classical
  have hs : S=insert u (named r v) := by
    rw [hshape]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, named]
    tauto
  have hneq : u ∉ named r v := by
    simp only [named,Finset.mem_insert,Finset.mem_singleton] at hne ⊢
    clear * - hne hu
    omega
  have h27361 : 27361 ∈ S := by rw [hs]; simp [named]
  have hOther (z : ℕ) (hz : z ∈ S) (he : z ≠ 6841) : 20000 ≤ z := by
    rw [hs] at hz
    simp only [named,Finset.mem_insert,Finset.mem_singleton] at hz
    clear * - hz hrv he hu
    rcases hrv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hf (z : ℕ) (hz : z ∈ S) : 6841 ≤ z := by
    by_cases he : z=6841
    · exact he.ge
    · exact (by decide : 6841 ≤ 20000).trans (hOther z hz he)
  have huQ : (200000000:ℚ) ≤ u := by exact_mod_cast hu.le
  have hu1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<200000000) huQ
  have hu4 := div_le_div_of_nonneg_left (a:=(4/3:ℚ)) (by norm_num) (by norm_num : (0:ℚ)<200000000) huQ
  obtain ⟨hx,hy⟩ := numeric hrv
  have hglobal : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*9) := by
    rw [hs,Finset.sum_insert hneq]
    linarith only [hy,hu1]
  have hQ : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 181/1000000 := by
    rw [hs,Finset.sum_insert hneq]
    have he : weight u = 4/3 := by simp [E1052Avoid27361NonMersenne.weight,show ¬ u≤2000000 by clear * - hu; omega]
    rw [he]
    linarith only [hx,hu4]
  obtain ⟨D⟩ := physical_data hn hS hAdm (fun z hz => (by decide : 4700 ≤ 6841).trans (hf z hz))
    h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
  have hnot : 27361 ∉ D.P := fun hp => ((D.mem_iff _).mp hp).2.2.2 h27361
  have hB := branch_facts D .reserved hf (fun z hz hc => hOther z hz (hc.resolve_left (by simp)))
  have hC := repeated_factor_cap D 6841 (4/(2097*9)) (by decide) hf hglobal (by norm_num)
  apply generic_finish hB hnot D.kernel_pos D.balance ha hC hglobal hQ
  · norm_num [E1052ThickAggregation.terminalBound,E1052ThickMersenne.lower,
      E1052ThickMersenne.budgetReciprocal,E1052ThickMersenne.threshold]
  · exact flags_compatible D
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound

end E1052Avoid27361Finish
#print axioms E1052Avoid27361Finish.pair_27361_false
