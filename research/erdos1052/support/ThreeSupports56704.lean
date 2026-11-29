import Physical56704
import Pair27361
import TwoDeepPairs

/-! Three seven-prime repeated supports remain at half-order 56704. -/
namespace E1052Row56704

set_option maxHeartbeats 1200000 in
theorem three_supports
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
    ∃ u t : ℕ, u.Prime ∧ u % 3 = 2 ∧ 200000000 < u ∧ u ∣ 2^56704 + 1 ∧
      u ∉ ({226817,2721793,59649589127497217,5704689200685129054721} : Finset ℕ) ∧
      (t=25609 ∨ t=26029 ∨ t=30781) ∧
      S = {6841,t} ∪ insert u {226817,2721793,59649589127497217,5704689200685129054721} := by
  obtain ⟨u,t,huP,hu3,hu,hd,hne,ht,hs⟩ := physical_classification hn hS hAdm hFat h3 h5 h7 h19 h31 hSmall
    h223 h991 h1783 ha h20 hThick hres hF hG
  refine ⟨u,t,huP,hu3,hu,hd,hne,?_,hs⟩
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (E1052Avoid27361Finish.pair_27361_false hn hS hAdm h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
      (r:=226817) (v:=2721793) (Or.inl ⟨rfl,rfl⟩) hu hne hs).elim
  · exact Or.inr (Or.inr rfl)
  · exact (E1052DeepFinish.deep_pair_false hn hS hAdm h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
      (r:=226817) (v:=2721793) (t:=35311) (Or.inl ⟨rfl,rfl,rfl⟩) hu hne hs).elim

end E1052Row56704
#print axioms E1052Row56704.three_supports
