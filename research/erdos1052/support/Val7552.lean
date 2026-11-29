import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
import Row11392Free

/-! Six forced repeated primes contradict the unitary abundance equation at half-order 7552
when the exponent of 211457 is four modulo eight. The finite coefficient estimate and
least-child forest are the checked improvements developed for the half-order 11392 row,
extending AlfredMelson's #56972. Charge and seed lemmas are from Draconna's #63120. -/

namespace HalfOrder7552
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open E1052ThickSetup E1052ThickFinish
open E1052ThickNonMersenne (weight)

private theorem prime211457 : Nat.Prime 211457 := by norm_num
private theorem prime1102471169 : Nat.Prime 1102471169 := by norm_num
private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem check_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p)^e = 1 := by
  simpa using zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr

private theorem check_power_ne_one {p g e : ℕ} (width : ℕ) {r : ℕ}
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = r) (hn : r % p ≠ 1 % p) : (g : ZMod p)^e ≠ 1 := by
  rw [zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr]
  exact zmod_ne_one hn

private def powerWidth (e : ℕ) : ℕ := e.log2 + 1

private abbrev represents (e : ℕ) : Prop :=
  (bitsOf e (powerWidth e)).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e

private theorem lucas_table (n g : ℕ) (rows : List (ℕ × ℕ))
    (hfull : represents (n-1) ∧ modCheck n g (n-1) (powerWidth (n-1)) = 1)
    (hfac : (rows.map (fun r => r.1 ^ r.2)).prod = n-1)
    (hrows : ∀ r ∈ rows,
      let e := (n-1)/r.1
      represents e ∧ modCheck n g e (powerWidth e) % n ≠ 1 % n)
    (hprime : ∀ q ∈ rows.map Prod.fst, q.Prime) : n.Prime := by
  apply lucas_primality n (g : ZMod n)
  · exact check_power_one (powerWidth (n-1)) hfull.1 hfull.2
  · intro p hp hd
    rw [←hfac] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp hx
    have hqPrime := hprime q (List.mem_map.mpr ⟨(q,k),hq,rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpx)
    subst p
    have htest := hrows (q,k) hq
    exact check_power_ne_one (powerWidth ((n-1)/q)) htest.1 rfl htest.2


private theorem prime7755061841 : Nat.Prime 7755061841 := by
  refine lucas_table 7755061841 3 [(2, 4), (5, 1), (83, 1), (199, 1), (5869, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime128905962161 : Nat.Prime 128905962161 := by
  refine lucas_table 128905962161 3 [(2, 4), (5, 1), (79, 1), (179, 1), (113947, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num


private def K : Finset ℕ :=
  {211457,1102471169,7755061841,128905962161,59649589127497217,5704689200685129054721}

set_option maxHeartbeats 2000000 in
private theorem impossible_six {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hFat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card ≤ 7)
    (hthick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hk : K ⊆ S) : False := by
  classical
  have kc : K.card = 6 := by decide +kernel
  have sc : S.card = 7 := by
    by_contra hs
    have eqv : K = S := Finset.eq_of_subset_of_card_le hk (by rw [kc]; clear * - hs hcard; omega)
    rw [←eqv] at hthick
    exact (not_lt_of_ge (by decide +kernel : (∏ z ∈ K, (1+5/(z:ℚ))) ≤ 2501/2500)) hthick
  obtain ⟨_, hr⟩ := E1052ThickBudget.fat_budget S S.card (fun z hz => (hAdm z hz).2) hFat
  conv at hr => rhs; rw [sc]
  have hr' : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*10) := by simpa only [Nat.cast_ofNat,show (7:ℚ)+3=10 by norm_num] using hr
  have hb : (∑ z ∈ S, 1/(z:ℚ)) ≤ 4/(2097*9) := hr'.trans (by norm_num)
  have hf (z : ℕ) (hz : z ∈ S) : 5200 ≤ z := by
    have hzq : (0:ℚ) < z := by exact_mod_cast ((hS z).mp hz).1.pos
    have hs : 1/(z:ℚ) ≤ ∑ t ∈ S, 1/(t:ℚ) :=
      Finset.single_le_sum (f:=fun t : ℕ => 1/(t:ℚ)) (fun t _ => by positivity) hz
    by_contra! hh
    have hlo : (z:ℚ) ≤ 5200 := by exact_mod_cast hh.le
    have hbad := (div_le_div_of_nonneg_left (a:=(1:ℚ)) (by norm_num) hzq hlo).trans (hs.trans hr')
    norm_num at hbad
  have ss : (S \ K).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hk
    rw [kc, sc] at h
    clear * - h
    omega
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp ss
  have humem : u ∈ S := (Finset.mem_sdiff.mp (by rw [hu]; simp : u ∈ S \ K)).1
  have hfree := E1052Row11392.term_one ((hS u).mp humem).1 (hf u humem)
    (E1052ThickNonMersenne.weight_coarse ((hS u).mp humem).1.pos)
  have hW : (∑ z ∈ S, weight z/(z:ℚ)) ≤ 168/1000000 := by
    rw [← Finset.sum_sdiff (f:=fun z : ℕ => weight z/(z:ℚ)) hk, hu, Finset.sum_singleton]
    have hfixed : (∑ z ∈ K, weight z/(z:ℚ)) ≤ 1/1000000 := by decide +kernel
    linarith only [hfree,hfixed]
  obtain ⟨D⟩ := physical_data hn hS hAdm hf h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha
  have hBranch := branch_facts D .low hf (fun z hz _ => hf z hz)
  have hC := repeated_factor_cap D 5200 (4/(2097*9)) (by decide) hf hb (by norm_num)
  apply generic_finish hBranch D.kernel_pos D.balance ha hC hb hW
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
    (hthick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hres : padicValNat 2 n % (2*7552) = 7552)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S) :
    256 ∣ n.factorization 211457 := by
  have pa : Nat.Prime 211457 := prime211457
  have pb : Nat.Prime 1102471169 := prime1102471169
  have ma := seed_member hn (Nat.lt_of_lt_of_le (by decide : 0<48) ha) (d:=7552) hres pa (by decide) (by decide +kernel)
  have mb := seed_member hn (Nat.lt_of_lt_of_le (by decide : 0<48) ha) (d:=7552) hres pb (by decide) (by decide +kernel)
  have hmin := fun z hz => (hAdm z hz).1
  have ra := charge_repeats hn hS hmin h5 pa (by decide) (by decide) ma (by decide)
  have rb := charge_repeats hn hS hmin h5 pb (by decide) (by decide) mb (by decide)
  have ban (d q : ℕ) (qp : q.Prime) (qh : q ≠ 2) (small : q<1899)
      (bad : q≠2 ∧ q≠3 ∧ q≠5 ∧ q≠7 ∧ q≠19 ∧ q≠31 ∧ q≠223 ∧ q≠991 ∧ q≠1783)
      (qd : q ∣ 211457^d+1) : n.factorization 211457 % (2*d) ≠ d := by
    intro he
    have qn := component_dvd hn pa ma qp qh (lift_odd_dvd he qd)
    rcases hSmall q qp qn small with h|h|h|h|h|h|h|h|h <;> clear * - h bad <;> omega
  have h4 : n.factorization 211457 % 8 ≠ 4 := by
    intro he
    have add (q : ℕ) (qp : q.Prime) (qh : q ≠ 2) (qf : q ≠ 5) (qm : q%3=2)
        (qd : q ∣ 211457^4+1) := charge_repeats hn hS hmin h5 qp qh qf
          (component_dvd hn pa ma qp qh (lift_odd_dvd (d:=4) he qd)) qm
    have p1 : Nat.Prime 7755061841 := prime7755061841
    have p2 : Nat.Prime 128905962161 := prime128905962161
    have s1 := add _ p1 (by decide) (by decide) (by decide) (by decide +kernel)
    have s2 := add _ p2 (by decide) (by decide) (by decide) (by decide +kernel)
    apply impossible_six hn hS hAdm hFat h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha hcard hthick
    simpa only [K,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro ra (And.intro rb (And.intro s1 (And.intro s2 (And.intro hF hG))))
  have b1 := ban 1 13 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b2 := ban 2 733 (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  have b8 := ban 8 17 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b16 := ban 16 353 (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  have b32 := ban 32 193 (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  have b64 := ban 64 769 (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  have b128 := ban 128 257 (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  clear * - h4 b1 b2 b8 b16 b32 b64 b128
  omega

end HalfOrder7552

#print axioms HalfOrder7552.exponent_dvd
