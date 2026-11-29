import Coeff56704

/-! Finite support alternatives for the 56704 and 45952 branches. -/
namespace E1052Row56704

open E1052ThickNonMersenne

private theorem at_least_of_budget {z L : ℕ} {b : ℚ} (hz : z.Prime)
    (hs : 1/(z:ℚ) ≤ b) (hl : b < 1/(L:ℚ)) : L < z := by
  by_contra! hc
  have hzQ : 0 < (z:ℚ) := by exact_mod_cast hz.pos
  have hcQ : (z:ℚ) ≤ L := by exact_mod_cast hc
  exact (not_lt_of_ge ((one_div_le_one_div_of_le hzQ hcQ).trans hs)) hl

private theorem pair_after {T : Finset ℕ} (hc : T.card = 2)
    (hp : ∀ z ∈ T, z.Prime)
    (hb : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/20970 - 1/226817 - 1/2721793)
    (j : ℕ) (hj : j ∈ T) (L : ℕ) (c : ℚ)
    (hL : 4/20970 - 1/226817 - 1/2721793 - 1/(j:ℚ) < 1/(L:ℚ))
    (hct : ∀ z ∈ T, L < z → weight z/(z:ℚ) ≤ c) :
    (∀ z ∈ T, z ≠ j → L < z) ∧
      (∑ z ∈ T, weight z/(z:ℚ)) ≤ weight j/(j:ℚ) + c := by
  classical
  let U := T.erase j
  have hsu : (∑ z ∈ U, 1/(z:ℚ)) + 1/(j:ℚ) = ∑ z ∈ T, 1/(z:ℚ) :=
    Finset.sum_erase_add T _ hj
  have hsw : (∑ z ∈ U, weight z/(z:ℚ)) + weight j/(j:ℚ) = ∑ z ∈ T, weight z/(z:ℚ) :=
    Finset.sum_erase_add T _ hj
  have h1 : U.card = 1 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem hj, hc]
  have hzL (z : ℕ) (hz : z ∈ U) : L < z := by
    apply at_least_of_budget (hp z (Finset.mem_of_mem_erase hz)) _ hL
    have hsingle := single_recip hz
    linarith only [hsingle, hsu, hb]
  constructor
  · intro z hz hneq
    exact hzL z (Finset.mem_erase.mpr ⟨hneq, hz⟩)
  · have hx := sum_uniform U c (fun z hz => hct z (Finset.mem_of_mem_erase hz) (hzL z hz))
    rw [h1] at hx
    norm_num only [Nat.cast_one, one_mul] at hx
    linarith

private theorem affine_sum (T : Finset ℕ) (a d : ℚ)
    (hh : ∀ z ∈ T, weight z/(z:ℚ) ≤ a*(1/(z:ℚ)) + d) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ a*(∑ z ∈ T, 1/(z:ℚ)) + T.card*d := by
  calc
    _ ≤ ∑ z ∈ T, (a*(1/(z:ℚ))+d) := Finset.sum_le_sum hh
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

def exceptional : Finset ℕ := {25609,26029,27361,30781,35311}

private theorem affine_bonus (T : Finset ℕ) (j : ℕ) (a d b : ℚ) (hb : 0 ≤ b)
    (hh : ∀ z ∈ T, weight z/(z:ℚ) ≤ a*(1/(z:ℚ)) + d + (if z=j then b else 0)) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ a*(∑ z ∈ T, 1/(z:ℚ)) + T.card*d + b := by
  have hsplit : (∑ z ∈ T, (if z=j then b else 0)) ≤ b := by
    classical
    by_cases hj : j ∈ T <;> simp [hj,hb]
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

private theorem two_coarse (T : Finset ℕ) (hp : ∀ z ∈ T, z.Prime)
    (h1 : 10321 ∈ T) (h2 : 15391 ∈ T) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ weight 10321/(10321:ℚ) + weight 15391/(15391:ℚ) +
      (27/20)*((∑ z ∈ T, 1/(z:ℚ)) - 1/10321 - 1/15391) := by
  let U := T.erase 10321
  let V := U.erase 15391
  have h2' : 15391 ∈ U := Finset.mem_erase.mpr ⟨by decide,h2⟩
  have hs1 := Finset.sum_erase_add T (fun z : ℕ => 1/(z:ℚ)) h1
  have hs2 := Finset.sum_erase_add U (fun z : ℕ => 1/(z:ℚ)) h2'
  have hw1 := Finset.sum_erase_add T (fun z : ℕ => weight z/(z:ℚ)) h1
  have hw2 := Finset.sum_erase_add U (fun z : ℕ => weight z/(z:ℚ)) h2'
  have hV := coarse_sum V (fun z hz => hp z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
  change (∑ z ∈ U, 1/(z:ℚ)) + _ = _ at hs1
  change (∑ z ∈ V, 1/(z:ℚ)) + _ = _ at hs2
  change (∑ z ∈ U, weight z/(z:ℚ)) + _ = _ at hw1
  change (∑ z ∈ V, weight z/(z:ℚ)) + _ = _ at hw2
  norm_num only [Nat.cast_ofNat] at hs1 hs2 hw1 hw2
  linarith only [hs1,hs2,hw1,hw2,hV]

theorem free_weight (T : Finset ℕ) (h : ℕ) (hh : 6 ≤ h)
    (hc : T.card+5=h) (hp : ∀ z ∈ T, z.Prime)
    (hb : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*((h:ℚ)+3))-1/226817-1/2721793) :
    (∑ z ∈ T, weight z/(z:ℚ)) ≤ 188/1000000 ∨
    ((∀ z ∈ T, z < 20000 → z = 6841) ∧ (∑ z ∈ T, weight z/(z:ℚ)) ≤ 19768/100000000) ∨
    (h=7 ∧ ∃ t ∈ exceptional, T = {6841,t}) := by
  classical
  by_cases h6 : h=6
  · left
    have h1 : T.card=1 := by omega
    rw [h6] at hb
    have hx := sum_uniform T (184/1000000) fun z hz => by
      have hl := at_least_of_budget (L:=4827) (hp z hz) ((single_recip hz).trans hb) (by norm_num)
      convert term_one (hp z hz) (by omega) using 1 <;> norm_num
    rw [h1] at hx
    norm_num at hx ⊢
    linarith
  by_cases h11 : 11 ≤ h
  · left
    have hq : (11:ℚ) ≤ h := by exact_mod_cast h11
    have hB : (4:ℚ)/(2097*((h:ℚ)+3)) ≤ 4/(2097*14) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hx := coarse_sum T hp
    linarith
  by_cases h7 : h=7
  · rw [h7] at hb
    have hc2 : T.card = 2 := by omega
    have hB : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/20970 - 1/226817 - 1/2721793 := by norm_num at hb ⊢; exact hb
    by_cases he : 6841 ∈ T
    · by_cases hbad : ∃ t ∈ exceptional, t ∈ T
      · right; right
        obtain ⟨t,ht,htT⟩ := hbad
        have htne : 6841 ≠ t := by rintro rfl; exact (by decide : 6841 ∉ exceptional) ht
        refine ⟨h7,t,ht,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
        · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro he htT
        · simp [hc2,htne]
      right; left
      have ⟨hL,hW⟩ := pair_after hc2 hp hB 6841 he 25128 (3115/100000000) (by norm_num)
        (fun z hz hl => by
          have hn {x : ℕ} (hx : x ∈ exceptional) : z ≠ x := fun e => hbad ⟨x,hx,e ▸ hz⟩
          simpa using term_large (hp z hz) (by omega) (hn (by decide)) (hn (by decide))
            (hn (by decide)) (hn (by decide)) (hn (by decide)))
      refine ⟨?_,by linarith only [hW,t6841]⟩
      intro z hz hsmall
      by_contra ne
      have hl := hL z hz ne
      omega
    left
    by_cases hd : 10321 ∈ T
    · have hW := (pair_after hc2 hp hB 10321 hd 11225 (7600/100000000) (by norm_num)
        (fun z hz hl => by simpa using term_middle (hp z hz) (by omega))).2
      linarith only [hW,t10321]
    by_cases hd' : 15391 ∈ T
    · have hW := (pair_after hc2 hp hB 15391 hd' 8264 (10800/100000000) (by norm_num)
        (fun z hz hl => by simpa using term_early (hp z hz) (by omega))).2
      linarith only [hW,t15391]
    have hW := affine_sum T (24/25) (47/10000000) fun z hz => by
      have hl := at_least_of_budget (L:=5377) (hp z hz) ((single_recip hz).trans hB) (by norm_num)
      convert term_clean (hp z hz) (by omega) (fun e => he (e ▸ hz)) (fun e => hd (e ▸ hz))
        (fun e => hd' (e ▸ hz)) using 1 <;> norm_num
    rw [hc2] at hW
    norm_num at hW hB
    linarith only [hW,hB]
  have h810 : h = 8 ∨ h = 9 ∨ h = 10 := by omega
  have hB8 : (∑ z ∈ T, 1/(z:ℚ)) ≤ 4/(2097*11)-1/226817-1/2721793 := by
    rcases h810 with rfl|rfl|rfl <;> norm_num at hb ⊢ <;> linarith
  by_cases he : 6841 ∈ T
  · right; left
    let U := T.erase 6841
    have hr : (∑ z ∈ U, 1/(z:ℚ)) + 1/(6841:ℚ) = ∑ z ∈ T, 1/(z:ℚ) :=
      Finset.sum_erase_add T _ he
    have hw : (∑ z ∈ U, weight z/(z:ℚ)) + weight 6841/(6841:ℚ) = ∑ z ∈ T, weight z/(z:ℚ) :=
      Finset.sum_erase_add T _ he
    constructor
    · intro z hz hlow
      by_contra ne
      have hzu : z ∈ U := Finset.mem_erase.mpr ⟨ne,hz⟩
      have hs := single_recip hzu
      have hb' : 1/(z:ℚ) ≤ 4/(2097*11)-1/226817-1/2721793-1/6841 := by linarith only [hr,hs,hB8]
      have hl := at_least_of_budget (L:=19999) (hp z hz) hb' (by norm_num)
      omega
    · have hcoarse := coarse_sum U (fun z hz => hp z (Finset.mem_of_mem_erase hz))
      linarith only [hr,hw,hcoarse,t6841,hB8]
  left
  by_cases hboth : 10321 ∈ T ∧ 15391 ∈ T
  · have hs := two_coarse T hp hboth.1 hboth.2
    linarith only [hs,t10321,t15391,hB8]
  let j : ℕ := if 10321 ∈ T then 10321 else 15391
  have hW := affine_bonus T j (24/25) (47/10000000) (94/10000000) (by norm_num) fun z hz => by
    have hl := at_least_of_budget (L:=5377) (hp z hz) ((single_recip hz).trans hB8) (by norm_num)
    by_cases hx : z=10321
    · subst z
      have hj : j=10321 := if_pos hz
      rw [hj,if_pos rfl]
      linarith only [t10321]
    by_cases hy : z=15391
    · subst z
      have hnot : 10321 ∉ T := fun a => hboth ⟨a,hz⟩
      have hj : j=15391 := if_neg hnot
      rw [hj,if_pos rfl]
      linarith only [t15391]
    have hn : z≠j := by dsimp [j]; split <;> assumption
    rw [if_neg hn,add_zero]
    convert term_clean (hp z hz) (by omega) (fun e => he (e ▸ hz)) hx hy using 1 <;> norm_num
  rcases h810 with rfl|rfl|rfl
  · have hcT : T.card=3 := by omega
    rw [hcT] at hW
    norm_num at hW hb
    linarith
  · have hcT : T.card=4 := by omega
    rw [hcT] at hW
    norm_num at hW hb
    linarith
  · have hcT : T.card=5 := by omega
    rw [hcT] at hW
    norm_num at hW hb
    linarith

end E1052Row56704
#print axioms E1052Row56704.free_weight
