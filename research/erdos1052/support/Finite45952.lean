import Bridge45952

/-! The seventh repeated prime belongs to the prime factors of the explicit
cofactor of the binary seed and is 2 modulo 3. -/
namespace E1052Row45952
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1

theorem classify_finite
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
      (t=27361 ∨ t=30781 ∨ (u=2757121 ∧ t=26029)) ∧
      S=({p,183809,u,59649589127497217,5704689200685129054721} : Finset ℕ) ∪ {6841,t} := by
  obtain ⟨hcard,u,p,t,hu,hp,hpL,ht,hset⟩ := classify hn hS hAdm hFat h3 h5 h7 h19 h31
    hSmall h223 h991 h1783 ha hThick hres hF hG
  obtain ⟨q,hq,hm,hqL,hd,hcop⟩ := HalfOrder45952.extra_prime
  have ha0 : 0 < padicValNat 2 n := by clear * - ha; omega
  have hq2 : q ≠ 2 := by clear * - hqL; omega
  have hq5 : q ≠ 5 := by clear * - hqL; omega
  have hqS := charge_repeats hn hS (fun z hz => (hAdm z hz).1) h5 hq hq2 hq5
    (seed_member hn ha0 hres hq hq2 hd) hm
  have hnF : q ≠ 59649589127497217 := by
    rintro rfl
    exact hcop (by decide +kernel)
  have hnG : q ≠ 5704689200685129054721 := by
    rintro rfl
    exact hcop (by decide +kernel)
  rw [hset] at hqS
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hqS
  have heq : q=p := by clear * - hqL hnF hnG hqS hu ht; omega
  have hfac : 2^45952+1=HalfOrder45952.namedProduct*HalfOrder45952.residual := by decide +kernel
  have hresidual : q ∣ HalfOrder45952.residual :=
    (hq.dvd_mul.mp (hfac ▸ hd)).resolve_left hcop
  subst q
  exact ⟨hcard,u,p,t,hu,hp,hpL,hm,hd,hresidual,ht,hset⟩

end E1052Row45952
#print axioms E1052Row45952.classify_finite
