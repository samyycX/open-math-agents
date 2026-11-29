import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4

/-!
# Counterexample to the linear-sized rich-triangle book obstruction

Start with m+4 points in general position. Choose four poles and m apices.
Complete the four base lines and the four pole rays through each apex to
four-point lines, avoiding all other existing pair-lines at every insertion.
The resulting set has at most 12+9m points and has no five collinear points.
With density 1/21 and arbitrarily large m, this refutes the reduction's H2.
It does not refute the original Erdos 101 conjecture.
-/

-- Credit: @samyycX



namespace BookRefutation
abbrev Plane := EuclideanSpace ℝ (Fin 2)
open scoped Classical

lemma pair_line_ne_top (a b : Plane) : line[ℝ, a, b] ≠ ⊤ := by
  intro h
  have hd := (collinear_pair ℝ a b).finrank_le_one
  have hs : vectorSpan ℝ ({a, b} : Set Plane) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Plane Plane h
  rw [hs, finrank_top] at hd
  norm_num [Plane] at hd

lemma pair_line_empty_interior (a b : Plane) :
    interior (line[ℝ, a, b] : Set Plane) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  exact pair_line_ne_top a b (by
    have htop := (line[ℝ, a, b]).convex.interior_nonempty_iff_affineSpan_eq_top.mp h
    simpa using htop)

lemma fresh_off_lines (S : Finset Plane) :
    ∃ r : Plane, r ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r ∉ line[ℝ, a, b] := by
  let C : Set (Set Plane) :=
    (fun ab : Plane × Plane => (line[ℝ, ab.1, ab.2] : Set Plane)ᶜ) ''
      ((S : Set Plane) ×ˢ (S : Set Plane))
  have hf : C.Finite := (S.finite_toSet.prod S.finite_toSet).image _
  have ho : ∀ c ∈ C, IsOpen c := by
    rintro c ⟨⟨a, b⟩, hab, rfl⟩
    exact (line[ℝ, a, b]).closed_of_finiteDimensional.isOpen_compl
  have hd : ∀ c ∈ C, Dense c := by
    rintro c ⟨⟨a, b⟩, hab, rfl⟩
    exact interior_eq_empty_iff_dense_compl.mp (pair_line_empty_interior a b)
  obtain ⟨r, hr⟩ := (hf.dense_sInter ho hd).nonempty
  have avoid (a b : Plane) (ha : a ∈ S) (hb : b ∈ S) : r ∉ line[ℝ, a, b] := by
    exact hr _ ⟨(a,b), ⟨ha,hb⟩, rfl⟩
  refine ⟨r, ?_, fun a ha b hb _ => avoid a b ha hb⟩
  intro hrs
  exact avoid r r hrs hrs (left_mem_affineSpan_pair ℝ r r)

lemma fresh_on_line (S : Finset Plane) (p q : Plane) (hpq : p ≠ q) :
    ∃ r : Plane, r ∈ line[ℝ, p, q] ∧ r ∉ S ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        line[ℝ, a, b] ≠ line[ℝ, p, q] → r ∉ line[ℝ, a, b] := by
  let f : ℝ → Plane := AffineMap.lineMap p q
  have hinj : Function.Injective f := AffineMap.lineMap_injective ℝ hpq
  have hfmem (t : ℝ) : f t ∈ line[ℝ, p, q] :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, rfl⟩
  let bad (a b : Plane) : Set ℝ :=
    if line[ℝ, a, b] = line[ℝ, p, q] then ∅ else {t | f t ∈ line[ℝ, a, b]}
  have hbad (a b : Plane) : (bad a b).Finite := by
    unfold bad
    split_ifs with h
    · exact Set.finite_empty
    · apply Set.Subsingleton.finite
      intro t ht u hu
      by_contra htu
      have hfu : f t ≠ f u := fun he => htu (hinj he)
      have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne ht hu hfu
      have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (hfmem t) (hfmem u) hfu
      exact h (h1.symm.trans h2)
  let E : Set ℝ := (f ⁻¹' (S : Set Plane)) ∪ ⋃ a ∈ (S : Set Plane), ⋃ b ∈ (S : Set Plane), bad a b
  have hE : E.Finite := (S.finite_toSet.preimage hinj.injOn).union
    (S.finite_toSet.biUnion fun a _ => S.finite_toSet.biUnion fun b _ => hbad a b)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset hE.toFinset
  have htE : t ∉ E := by simpa using ht
  refine ⟨f t, hfmem t, ?_, ?_⟩
  · intro hft
    exact htE (Or.inl hft)
  · intro a ha b hb hab hline hft
    apply htE
    right
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha,
      Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, by simpa [bad, hline] using hft⟩⟩⟩⟩

end BookRefutation


namespace BookRefutation
open scoped Classical

lemma insert_general_position (P : Finset Plane) (r : Plane)
    (hP : ∀ a b : Plane, a ≠ b →
      (P.filter fun x => x ∈ line[ℝ, a, b]).card ≤ 2)
    (hr : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → r ∉ line[ℝ, a, b]) :
    ∀ a b : Plane, a ≠ b →
      ((insert r P).filter fun x => x ∈ line[ℝ, a, b]).card ≤ 2 := by
  intro a b hab
  by_cases hrL : r ∈ line[ℝ, a, b]
  · have hsmall : (P.filter fun x => x ∈ line[ℝ, a, b]).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro c hc d hd
      obtain ⟨hcP, hcL⟩ := Finset.mem_filter.mp hc
      obtain ⟨hdP, hdL⟩ := Finset.mem_filter.mp hd
      by_contra hcd
      have heq : line[ℝ, c, d] = line[ℝ, a, b] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hcL hdL hcd
      exact hr c hcP d hdP hcd (heq.symm ▸ hrL)
    rw [Finset.filter_insert, if_pos hrL]
    exact (Finset.card_insert_le _ _).trans (by omega)
  · simpa [Finset.filter_insert, hrL] using hP a b hab

lemma general_position (n : ℕ) :
    ∃ P : Finset Plane, P.card = n ∧
      ∀ a b : Plane, a ≠ b →
        (P.filter fun x => x ∈ line[ℝ, a, b]).card ≤ 2 := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, hcard, hP⟩ := ih
    obtain ⟨r, hr, havoid⟩ := fresh_off_lines P
    exact ⟨insert r P, by simp [hr, hcard], insert_general_position P r hP havoid⟩

lemma pair_trace_eq (P : Finset Plane)
    (hP : ∀ a b : Plane, a ≠ b →
      (P.filter fun x => x ∈ line[ℝ, a, b]).card ≤ 2)
    {a b : Plane} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    (P.filter fun x => x ∈ line[ℝ, a, b]) = {a, b} := by
  have hsub : ({a, b} : Finset Plane) ⊆ P.filter fun x => x ∈ line[ℝ, a, b] := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
    · rw [hxb]
      exact Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  simpa [Finset.card_pair hab] using hP a b hab

lemma pair_trace_card (P : Finset Plane)
    (hP : ∀ a b : Plane, a ≠ b →
      (P.filter fun x => x ∈ line[ℝ, a, b]).card ≤ 2)
    {a b : Plane} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    (P.filter fun x => x ∈ line[ℝ, a, b]).card = 2 := by
  rw [pair_trace_eq P hP ha hb hab, Finset.card_pair hab]

lemma general_position_noncollinear (P : Finset Plane)
    (hP : ∀ a b : Plane, a ≠ b →
      (P.filter fun x => x ∈ line[ℝ, a, b]).card ≤ 2)
    {a b c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) := by
  intro hcol
  have hcL : c ∈ line[ℝ, a, b] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  have hct : c ∈ P.filter fun x => x ∈ line[ℝ, a, b] := Finset.mem_filter.mpr ⟨hc, hcL⟩
  rw [pair_trace_eq P hP ha hb hab] at hct
  simp only [Finset.mem_insert, Finset.mem_singleton] at hct
  exact hct.elim (fun h => hac h.symm) (fun h => hbc h.symm)

end BookRefutation


/- Add points to finitely many specified lines while preserving all other old incidences. -/

open EuclideanGeometry
open scoped Classical

namespace BookRefutation

noncomputable section

def trace (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
  S.filter (fun x => x ∈ L)

def LineCap (S : Finset ℝ²) (k : ℕ) : Prop :=
  ∀ a b : ℝ², a ≠ b → (trace S (line[ℝ, a, b])).card ≤ k

lemma trace_mono {S T : Finset ℝ²} (h : S ⊆ T) (L : AffineSubspace ℝ ℝ²) :
    trace S L ⊆ trace T L := Finset.filter_subset_filter _ h

lemma trace_insert_of_not_mem {S : Finset ℝ²} {r : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hr : r ∉ L) : trace (insert r S) L = trace S L := by
  simp [trace, Finset.filter_insert, hr]

lemma trace_insert_of_mem {S : Finset ℝ²} {r : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hr : r ∈ L) : trace (insert r S) L = insert r (trace S L) := by
  simp [trace, Finset.filter_insert, hr]

lemma trace_insert_card_of_mem {S : Finset ℝ²} {r : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hrS : r ∉ S) (hrL : r ∈ L) :
    (trace (insert r S) L).card = (trace S L).card + 1 := by
  rw [trace_insert_of_mem hrL, Finset.card_insert_of_notMem]
  exact fun h => hrS (Finset.mem_filter.mp h).1

lemma line_eq_of_two_mem {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

lemma cap_insert_on_line {S : Finset ℝ²} {p q r : ℝ²} {k : ℕ}
    (hk : 2 ≤ k) (hcap : LineCap S k) (hrS : r ∉ S)
    (hsmall : (trace S (line[ℝ, p, q])).card < k)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      line[ℝ, a, b] ≠ line[ℝ, p, q] → r ∉ line[ℝ, a, b]) :
    LineCap (insert r S) k := by
  intro a b hab
  by_cases hr : r ∈ line[ℝ, a, b]
  · rw [trace_insert_card_of_mem hrS hr]
    by_cases hsmall' : (trace S (line[ℝ, a, b])).card ≤ 1
    · omega
    · have htwo : 1 < (trace S (line[ℝ, a, b])).card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp htwo
      obtain ⟨huS, huL⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hvL⟩ := Finset.mem_filter.mp hv
      have heq : line[ℝ, u, v] = line[ℝ, a, b] := line_eq_of_two_mem huv huL hvL
      have heq' : line[ℝ, u, v] = line[ℝ, p, q] := by
        by_contra hne
        exact havoid u huS v hvS huv hne (heq.symm ▸ hr)
      rw [← heq, heq']
      omega
  · rw [trace_insert_of_not_mem hr]
    exact hcap a b hab

lemma fill_line (S : Finset ℝ²) (p q : ℝ²) (hpq : p ≠ q)
    (hcap : LineCap S 4) (htwo : (trace S (line[ℝ, p, q])).card = 2) :
    ∃ U : Finset ℝ², S ⊆ U ∧ U.card = S.card + 2 ∧ LineCap U 4 ∧
      (trace U (line[ℝ, p, q])).card = 4 ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → line[ℝ, a, b] ≠ line[ℝ, p, q] →
        trace U (line[ℝ, a, b]) = trace S (line[ℝ, a, b]) := by
  obtain ⟨r, hrL, hrS, hravoid⟩ := fresh_on_line S p q hpq
  have hrsmall : (trace S (line[ℝ, p, q])).card < 4 := by omega
  have hcapr : LineCap (insert r S) 4 :=
    cap_insert_on_line (by decide) hcap hrS hrsmall hravoid
  have hthree : (trace (insert r S) (line[ℝ, p, q])).card = 3 := by
    rw [trace_insert_card_of_mem hrS hrL, htwo]
  obtain ⟨s, hsL, hsS, hsavoid⟩ := fresh_on_line (insert r S) p q hpq
  refine ⟨insert s (insert r S), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  · rw [Finset.card_insert_of_notMem hsS, Finset.card_insert_of_notMem hrS]
  · apply cap_insert_on_line (by decide) hcapr hsS _ hsavoid
    omega
  · rw [trace_insert_card_of_mem hsS hsL, hthree]
  · intro a ha b hb hab hne
    rw [trace_insert_of_not_mem (hsavoid a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb) hab hne),
      trace_insert_of_not_mem (hravoid a ha b hb hab hne)]

def Supported (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = line[ℝ, p, q]

/-- Fill a finite collection of two-point lines to four-point lines. Every other line
through two original points keeps its original trace. -/
theorem saturate_lines (F : Finset (AffineSubspace ℝ ℝ²)) :
    ∀ S : Finset ℝ², LineCap S 4 →
      (∀ L ∈ F, Supported S L ∧ (trace S L).card = 2) →
      ∃ U : Finset ℝ², S ⊆ U ∧ U.card = S.card + 2 * F.card ∧ LineCap U 4 ∧
        (∀ L ∈ F, (trace U L).card = 4) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → line[ℝ, a, b] ∉ F →
          trace U (line[ℝ, a, b]) = trace S (line[ℝ, a, b]) := by
  induction F using Finset.induction_on with
  | empty =>
    intro S hcap _
    exact ⟨S, Finset.Subset.refl S, by simp, hcap, by simp, by simp⟩
  | @insert L F hLF ih =>
    intro S hcap hlines
    obtain ⟨⟨p, hp, q, hq, hpq, hL⟩, htwo⟩ := hlines L (by simp)
    subst L
    obtain ⟨T, hST, hTcard, hTcap, hTfour, hpres⟩ := fill_line S p q hpq hcap htwo
    have hF : ∀ K ∈ F, Supported T K ∧ (trace T K).card = 2 := by
      intro K hK
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hKtwo⟩ := hlines K (Finset.mem_insert_of_mem hK)
      have hne : line[ℝ, a, b] ≠ line[ℝ, p, q] := by
        intro heq
        exact hLF (heq ▸ hK)
      exact ⟨⟨a, hST ha, b, hST hb, hab, rfl⟩, (hpres a ha b hb hab hne) ▸ hKtwo⟩
    obtain ⟨U, hTU, hUcard, hUcap, hUfour, hUpres⟩ := ih T hTcap hF
    refine ⟨U, hST.trans hTU, ?_, hUcap, ?_, ?_⟩
    · rw [hUcard, hTcard, Finset.card_insert_of_notMem hLF]
      omega
    · intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKF
      · rw [hUpres p (hST hp) q (hST hq) hpq hLF]
        exact hTfour
      · exact hUfour K hKF
    · intro a ha b hb hab hnot
      have hnF : line[ℝ, a, b] ∉ F := fun h => hnot (Finset.mem_insert_of_mem h)
      have hne : line[ℝ, a, b] ≠ line[ℝ, p, q] := fun h => hnot (by simp [h])
      rw [hUpres a (hST ha) b (hST hb) hab hnF, hpres a ha b hb hab hne]

end

end BookRefutation


/- Select the four poles and bound the number of lines to be completed. -/

open EuclideanGeometry

namespace BookRefutation

theorem choose_poles {P : Finset ℝ²} {m : ℕ} (hcard : P.card = m + 4) :
    ∃ (x0 x1 y0 y1 : ℝ²) (W : Finset ℝ²),
      x0 ∈ P ∧ x1 ∈ P ∧ y0 ∈ P ∧ y1 ∈ P ∧
      x0 ≠ x1 ∧ x0 ≠ y0 ∧ x0 ≠ y1 ∧ x1 ≠ y0 ∧ x1 ≠ y1 ∧ y0 ≠ y1 ∧
      W ⊆ P ∧ W.card = m ∧
      x0 ∉ W ∧ x1 ∉ W ∧ y0 ∉ W ∧ y1 ∉ W := by
  classical
  obtain ⟨x0, x1, y0, y1, hx0, hx1, hy0, hy1, h01, h00, h0y, h10, h11, hyy⟩ :=
    Finset.three_lt_card_iff.mp (show 3 < P.card by omega)
  let Q : Finset ℝ² := {x0, x1, y0, y1}
  have hQ : Q ⊆ P := by simp [Q, Finset.insert_subset_iff, hx0, hx1, hy0, hy1]
  have hQcard : Q.card = 4 := by simp [Q, h01, h00, h0y, h10, h11, hyy]
  refine ⟨x0, x1, y0, y1, P \ Q, hx0, hx1, hy0, hy1,
    h01, h00, h0y, h10, h11, hyy, Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hQ, hQcard, hcard]
    omega
  all_goals simp [Q]

noncomputable def bookLines (x0 x1 y0 y1 : ℝ²) (W : Finset ℝ²) :
    Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (({x0, x1} : Finset ℝ²) ×ˢ ({y0, y1} : Finset ℝ²)).image
      (fun ab => line[ℝ, ab.1, ab.2]) ∪
    (({x0, x1, y0, y1} : Finset ℝ²) ×ˢ W).image
      (fun ab => line[ℝ, ab.1, ab.2])

theorem bookLines_card_le (x0 x1 y0 y1 : ℝ²) (W : Finset ℝ²)
    (h01 : x0 ≠ x1) (h00 : x0 ≠ y0) (h0y : x0 ≠ y1)
    (h10 : x1 ≠ y0) (h11 : x1 ≠ y1) (hyy : y0 ≠ y1) :
    (bookLines x0 x1 y0 y1 W).card ≤ 4 + 4 * W.card := by
  classical
  unfold bookLines
  apply le_trans (Finset.card_union_le _ _)
  apply le_trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  simp [Finset.card_product, h01, h00, h0y, h10, h11, hyy]

end BookRefutation


/- Translate finite line counts into the geometric conditions of the rich-book target. -/

open EuclideanGeometry
open scoped Classical

namespace BookRefutation

lemma nonCollinearFor_five_of_lineCap {S : Finset ℝ²} (hcap : LineCap S 4) :
    NonCollinearFor 5 (S : Set ℝ²) := by
  intro A hAS hAfin hAcard hcol
  have hcard : hAfin.toFinset.card = 5 := by
    simpa only [Set.ncard_eq_toFinset_card A hAfin] using hAcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < hAfin.toFinset.card by omega)
  have haA := hAfin.mem_toFinset.mp ha
  have hbA := hAfin.mem_toFinset.mp hb
  have hsub : hAfin.toFinset ⊆ trace S (line[ℝ, a, b]) := by
    intro p hp
    have hpA := hAfin.mem_toFinset.mp hp
    exact Finset.mem_filter.mpr ⟨hAS hpA,
      hcol.mem_affineSpan_of_mem_of_ne haA hbA hpA hab⟩
  have := (Finset.card_le_card hsub).trans (hcap a b hab)
  omega

lemma rich_line_of_trace_four {S : Finset ℝ²} {a b : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hcard : (trace S (line[ℝ, a, b])).card = 4) :
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩
  have hset : ((trace S (line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [trace, and_comm]
  rw [← hset, Set.ncard_coe_finset]
  exact hcard

lemma rich_line_of_supported_trace_four {P S : Finset ℝ²}
    (hPS : P ⊆ S) {L : AffineSubspace ℝ ℝ²} (hL : Supported P L)
    (hcard : (trace S L).card = 4) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hL
  exact rich_line_of_trace_four (hPS ha) (hPS hb) hab hcard

lemma trace_pair_eq_two_of_lineCap {P : Finset ℝ²} (hcap : LineCap P 2)
    {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    (trace P (line[ℝ, a, b])).card = 2 := by
  have hsub : ({a, b} : Finset ℝ²) ⊆ trace P (line[ℝ, a, b]) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ℝ _ _⟩
  have hlo : 2 ≤ (trace P (line[ℝ, a, b])).card := by
    simpa [hab] using Finset.card_le_card hsub
  exact le_antisymm (hcap a b hab) hlo


end BookRefutation


/- A linear-size family of rich triangle books refutes the purported book obstruction. -/

open EuclideanGeometry
open scoped Classical

namespace BookRefutation

open OMA.R_Erdos101_erdos_101_R19_H2_R4

/-- A compact sufficient interface for a family of linear-size rich books. -/
def HasBooks : Prop :=
  ∀ m : ℕ, ∃ (S W : Finset ℝ²) (x0 x1 y0 y1 : ℝ²),
    S.card ≤ 12 + 9 * m ∧ W.card = m ∧
    NonCollinearFor 5 (S : Set ℝ²) ∧
    x0 ∈ S ∧ x1 ∈ S ∧ y0 ∈ S ∧ y1 ∈ S ∧
    x0 ≠ x1 ∧ x0 ≠ y0 ∧ x0 ≠ y1 ∧ x1 ≠ y0 ∧ x1 ≠ y1 ∧ y0 ≠ y1 ∧
    W ⊆ S ∧ x0 ∉ W ∧ x1 ∉ W ∧ y0 ∉ W ∧ y1 ∉ W ∧
    (∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²),
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    (∀ p ∈ ({x0, x1, y0, y1} : Finset ℝ²), ∀ z ∈ W,
      line[ℝ, p, z] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    (∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²), ∀ z ∈ W,
      ¬ Collinear ℝ ({x, y, z} : Set ℝ²))

theorem not_H2_of_books (hbooks : HasBooks) : ¬ H2 := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 21) (by norm_num)
  obtain ⟨S, W, x0, x1, y0, y1, hScard, hWcard, hno5,
    hx0S, hx1S, hy0S, hy1S, hx01, hx0y0, hx0y1, hx1y0, hx1y1, hy01,
    hWS, hx0W, hx1W, hy0W, hy1W, hbase, hrays, hnc⟩ := hbooks (N + 1)
  have hlarge : N ≤ S.card := by
    have := Finset.card_le_card hWS
    omega
  have hdense : (1 / 21 : ℝ) * S.card ≤ W.card := by
    have hS : (S.card : ℝ) ≤ 12 + 9 * ((N : ℝ) + 1) := by
      exact_mod_cast hScard
    have hW : (W.card : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hWcard
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  apply hN S W x0 x1 y0 y1 hlarge hno5
    hx0S hx1S hy0S hy1S hx01 hx0y0 hx0y1 hx1y0 hx1y1 hy01
    hWS hx0W hx1W hy0W hy1W hdense
    (hbase x0 (by simp) y0 (by simp))
    (hbase x0 (by simp) y1 (by simp))
    (hbase x1 (by simp) y0 (by simp))
    (hbase x1 (by simp) y1 (by simp))
  intro x hx y hy z hz
  have hxP : x ∈ ({x0, x1, y0, y1} : Finset ℝ²) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hyP : y ∈ ({x0, x1, y0, y1} : Finset ℝ²) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    tauto
  have hxS : x ∈ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hyS : y ∈ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hxW : x ∉ W := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hyW : y ∉ W := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hxy := hbase x hx y hy
  have hxz := hrays x hxP z hz
  have hyz := hrays y hyP z hz
  have hzx : line[ℝ, z, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    simpa only [Set.pair_comm] using hxz
  have hncxyz := hnc x hx y hy z hz
  exact ⟨hncxyz, hxz, hyz,
    apex_ray_occupancy_le_three hxS hWS hxW hxz,
    apex_ray_occupancy_le_three hyS hWS hyW hyz,
    rich_triangle_nine_point_menelaus hxS hyS (hWS hz) hncxyz hxy hyz hzx⟩


end BookRefutation


/- Complete the four base lines and the four rays through every apex. -/

open EuclideanGeometry

namespace BookRefutation

theorem constructed_books : HasBooks := by
  classical
  intro m
  obtain ⟨P, hPcard, hPcap⟩ := general_position (m + 4)
  obtain ⟨x0, x1, y0, y1, W, hx0, hx1, hy0, hy1,
    h01, h00, h0y, h10, h11, hyy, hWP, hWcard, hx0W, hx1W, hy0W, hy1W⟩ :=
    choose_poles hPcard
  let Q : Finset ℝ² := {x0, x1, y0, y1}
  let A : Finset ℝ² := {x0, x1}
  let B : Finset ℝ² := {y0, y1}
  have hQP : Q ⊆ P := by
    simp [Q, Finset.insert_subset_iff, hx0, hx1, hy0, hy1]
  have hQW : ∀ p ∈ Q, p ∉ W := by
    intro p hp
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hAQ : A ⊆ Q := by simp [A, Q, Finset.insert_subset_iff]
  have hBQ : B ⊆ Q := by simp [B, Q, Finset.insert_subset_iff]
  have hcross : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    intro x hx y hy
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
  have hray_ne : ∀ p ∈ Q, ∀ z ∈ W, p ≠ z := by
    intro p hp z hz heq
    apply hQW p hp
    simpa only [heq] using hz
  let F := bookLines x0 x1 y0 y1 W
  have hlines : ∀ L ∈ F, Supported P L ∧ (trace P L).card = 2 := by
    intro L hL
    simp only [F, bookLines, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hL
    rcases hL with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
    · have hxP := hQP (hAQ hx)
      have hyP := hQP (hBQ hy)
      have hxy := hcross x hx y hy
      exact ⟨⟨x, hxP, y, hyP, hxy, rfl⟩,
        pair_trace_card P hPcap hxP hyP hxy⟩
    · have hpP := hQP hp
      have hzP := hWP hz
      have hpz := hray_ne p hp z hz
      exact ⟨⟨p, hpP, z, hzP, hpz, rfl⟩,
        pair_trace_card P hPcap hpP hzP hpz⟩
  have hcap4 : LineCap P 4 := by
    intro a b hab
    exact (hPcap a b hab).trans (by decide)
  obtain ⟨S, hPS, hScard, hScap, hfour, _⟩ := saturate_lines F P hcap4 hlines
  have hsize : S.card ≤ 12 + 9 * m := by
    have hF := bookLines_card_le x0 x1 y0 y1 W h01 h00 h0y h10 h11 hyy
    change F.card ≤ 4 + 4 * W.card at hF
    omega
  have hrich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    exact rich_line_of_supported_trace_four hPS (hlines L hL).1 (hfour L hL)
  have hbase_mem : ∀ x ∈ A, ∀ y ∈ B, line[ℝ, x, y] ∈ F := by
    intro x hx y hy
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  have hray_mem : ∀ p ∈ Q, ∀ z ∈ W, line[ℝ, p, z] ∈ F := by
    intro p hp z hz
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p, z), Finset.mem_product.mpr ⟨hp, hz⟩, rfl⟩)
  refine ⟨S, W, x0, x1, y0, y1, hsize, hWcard,
    nonCollinearFor_five_of_lineCap hScap,
    hPS hx0, hPS hx1, hPS hy0, hPS hy1,
    h01, h00, h0y, h10, h11, hyy, hWP.trans hPS,
    hx0W, hx1W, hy0W, hy1W, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact hrich _ (hbase_mem x hx y hy)
  · intro p hp z hz
    exact hrich _ (hray_mem p hp z hz)
  · intro x hx y hy z hz
    exact general_position_noncollinear P hPcap
      (hQP (hAQ hx)) (hQP (hBQ hy)) (hWP hz)
      (hcross x hx y hy) (hray_ne x (hAQ hx) z hz) (hray_ne y (hBQ hy) z hz)

theorem book_obstruction_false :
    ¬ OMA.R_Erdos101_erdos_101_R19_H2_R4.H2 := not_H2_of_books constructed_books


end BookRefutation


theorem OMA.disproof : ¬ (OMA.R_Erdos101_erdos_101_R19_H2_R4.H2) :=
  BookRefutation.book_obstruction_false
