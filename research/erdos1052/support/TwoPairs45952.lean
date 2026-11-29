import Finite45952
import Pair27361

/-! Eliminating the case where 27361 is repeated leaves two possible partners for 6841. -/
namespace E1052Row45952

theorem classify_two_pairs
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
      p % 3 = 2 ∧ p ∣ 2^45952+1 ∧ p ∣ HalfOrder45952.residual ∧
      (t=30781 ∨ (u=2757121 ∧ t=26029)) ∧
      S=({p,183809,u,59649589127497217,5704689200685129054721} : Finset ℕ) ∪ {6841,t} := by
  obtain ⟨hcard,u,p,t,hu,hp,hpL,hm,hd,hr,ht,hs⟩ := classify_finite hn hS hAdm hFat
    h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha hThick hres hF hG
  rcases ht with ht | ht
  · subst t
    exfalso
    have hc : HalfOrder45952.residual.Coprime HalfOrder45952.namedProduct := by decide +kernel
    have hcop : ¬ p ∣ HalfOrder45952.namedProduct := fun h =>
      hp.not_dvd_one ((hc.coprime_dvd_left hr).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) h)
    have hnF : p ≠ 59649589127497217 := by rintro rfl; exact hcop (by decide +kernel)
    have hnG : p ≠ 5704689200685129054721 := by rintro rfl; exact hcop (by decide +kernel)
    have hrow : E1052Avoid27361Finish.row 183809 u := by
      rcases hu with rfl|rfl <;> simp [E1052Avoid27361Finish.row]
    apply E1052Avoid27361Finish.pair_27361_false hn hS hAdm h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
      (r:=183809) (v:=u) (u:=p) hrow hpL
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      clear * - hpL hu hnF hnG
      omega
    · rw [hs,Finset.union_comm]
  · exact ⟨hcard,u,p,t,hu,hp,hpL,hm,hd,hr,ht,hs⟩

end E1052Row45952
#print axioms E1052Row45952.classify_two_pairs
