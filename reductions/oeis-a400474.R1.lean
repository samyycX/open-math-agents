import OMAStatements.S_oeis_a400474

/-!
The OEIS entry gives the correspondence between interior points and triples of
angles, and Dergiades gives barycentric coordinates for prescribed angles.
After taking angle floors, decreasing their sum to n − 2 enlarges the allowed
set. Every triple of floors of sum n − 2 is realized by vertex angles
π / n times the respective floor plus 2 / 3.

To optimize, cap failures are pairwise disjoint. Smoothing the floors minimizes
these losses, and the balanced case can then be evaluated by inclusion-exclusion.
-/

namespace OMA.R_oeis_a400474_R1

open OMA.S_oeis_a400474

/-- Express the geometric maximum as a maximum over integer angle floors. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  let count := fun a b c : ℕ =>
    (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + a < n ∧ y + b < n ∧ z + c < n)).card
  a n = sSup {m : ℕ | ∃ p q r : ℕ, p + q + r = n - 2 ∧ m = count p q r}

/-- Balancing the three floors of sum n − 2 attains the maximum. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let count := fun a b c : ℕ =>
    (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + a < n ∧ y + b < n ∧ z + c < n)).card
  ∀ p q r : ℕ, p + q + r = n - 2 →
    count p q r ≤ count ((n - 2) / 3) ((n - 2 + 1) / 3) ((n - 2 + 2) / 3)

/-- Evaluate the count at the balanced floors. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  let count := fun a b c : ℕ =>
    (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + a < n ∧ y + b < n ∧ z + c < n)).card
  3 * (count ((n - 2) / 3) ((n - 2 + 1) / 3) ((n - 2 + 2) / 3) : ℤ) =
    (n : ℤ) ^ 2 - 4 * n + c n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a400474.main := by
  intro geometry balance evaluate n hn
  have hgeom := geometry n hn
  have hmax := balance n hn
  have hvalue := evaluate n hn
  rw [hgeom]
  convert hvalue using 2
  apply congrArg (fun m : ℕ => (m : ℤ))
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨_, _, _, by omega, rfl⟩
  · rintro m ⟨p, q, r, hsum, rfl⟩
    exact hmax p q r hsum

end OMA.R_oeis_a400474_R1
