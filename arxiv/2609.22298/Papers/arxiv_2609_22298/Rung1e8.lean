module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Frontier Certificates for Erdős Problem 414", arXiv:2609.22298 (v1),
   https://arxiv.org/abs/2609.22298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22298.Rung1e8Win1
public import Papers.arxiv_2609_22298.Rung1e8Win2
public import Papers.arxiv_2609_22298.Rung1e8Win3
public import Papers.arxiv_2609_22298.Rung1e8Win4
public import Papers.arxiv_2609_22298.Rung1e8Above1
public import Papers.arxiv_2609_22298.Rung1e8Above2
public import Papers.arxiv_2609_22298.Rung1e8Above3
public import Papers.arxiv_2609_22298.Rung1e8Above4
public import Papers.arxiv_2609_22298.Rung1e8Above5

/-!
# Certified Frontier Rung $N = 10^8$ (`arXiv:2609.22298v1`, Sections 4–5)

This module combines the four window-phase segments (`Rung1e8Win1`..`Rung1e8Win4`, $W = 20000$
window entries) and five above-phase segments (`Rung1e8Above1`..`Rung1e8Above5`, $24530$ orbit
nodes above $10^8$ with $|F_{10^8}| = 13$ crossing points and target $t = 100180126$) to establish:

- **Theorem 4.1 (`\label{thm:rungs}`, $N = 10^8$ rung, `coal_below_1e8`)**: every pair of
  positive integers $a, b < 10^8$ coalesces under $h(n) = n + \tau(n)$.
- **Section 5, item 1 (`\label{sec:checklist}`, `not_coal_below_1e8_of_not_coal`)**: for any
  hypothetical counterexample $a \not\sim b$, at least one of $a, b$ lies in a component
  containing no positive integer below $10^8$.
-/

public section

namespace Papers.arxiv_2609_22298

/-- Full composed window-phase run for $N = 10^8, W = 20000$ ($[99980000, 100000000)$). -/
private theorem rung1e8_winRun :
    ValidWinRun 100000000 (100000000 - 20000) [] 100000000
      [ 100000000, 100000001, 100000002, 100000007, 100000008, 100000014, 100000020,
        100000023, 100000024, 100000038, 100000047, 100000224, 100000476 ] :=
  ((rung1e8_winRun1.trans rung1e8_winRun2).trans rung1e8_winRun3).trans rung1e8_winRun4

/-- Full composed above-phase run for $N = 10^8$ ($24530$ nodes above $10^8$, target
$t = 100180126$). -/
private theorem rung1e8_aboveRun :
    ValidAboveRun
      [ 100000000, 100000001, 100000002, 100000007, 100000008, 100000014, 100000020,
        100000023, 100000024, 100000038, 100000047, 100000224, 100000476 ]
      [100180126] :=
  (((rung1e8_aboveRun1.trans rung1e8_aboveRun2).trans rung1e8_aboveRun3).trans
    rung1e8_aboveRun4).trans rung1e8_aboveRun5

/-- **Theorem 4.1 (`arXiv:2609.22298v1`, `\label{thm:rungs}`, $N = 10^8$ rung)**:
every pair of positive integers $a, b < 10^8$ coalesces under $h(n) = n + \tau(n)$. -/
theorem coal_below_1e8 (a b : ℕ) (ha0 : 0 < a) (ha : a < 10 ^ 8)
    (hb0 : 0 < b) (hb : b < 10 ^ 8) : Coal a b :=
  coal_below_of_validRuns (W := 20000) (t := 100180126) (by decide) (by decide)
    rung1e8_winRun rung1e8_aboveRun ha0 ha hb0 hb

/-- **Section 5, item 1 (`arXiv:2609.22298v1`, `\label{sec:checklist}`)**:
If $a \not\sim b$, then at least one of $a$, $b$ lies in a component containing no positive
integer below $10^8$ (by Theorem 4.1 `coal_below_1e8` and Lemma 2.1 `coal_symm`, `coal_trans`). -/
theorem not_coal_below_1e8_of_not_coal {a b : ℕ} (hnot : ¬ Coal a b) :
    (∀ c : ℕ, 0 < c → c < 10 ^ 8 → ¬ Coal a c) ∨
      (∀ c : ℕ, 0 < c → c < 10 ^ 8 → ¬ Coal b c) := by
  by_contra h
  push Not at h
  obtain ⟨⟨c₁, hc₁0, hc₁, hac₁⟩, ⟨c₂, hc₂0, hc₂, hbc₂⟩⟩ := h
  have hc₁c₂ : Coal c₁ c₂ := coal_below_1e8 c₁ c₂ hc₁0 hc₁ hc₂0 hc₂
  exact hnot (coal_trans hac₁ (coal_trans hc₁c₂ (coal_symm hbc₂)))

end Papers.arxiv_2609_22298
