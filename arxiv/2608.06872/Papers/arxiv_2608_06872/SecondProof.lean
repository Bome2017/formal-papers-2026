module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06872.FirstProof

import Mathlib.Data.Fintype.Powerset

/-!
# Second Proof: Streamlined Decision-Tree Elections and Factor-of-Two Improvement

This module formalizes Section 4 (`\label{sec:sp}`, "Second proof", lines 307–370) and Figure 1
(`\label{fig:sorting-tree}` in `diagram.tex`) of
Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`):

1. **Candidate pairs and decision-tree sorting (`SecondProofCandidate`, `secondProofBlockScore`,
   `secondProofOrderV`, `secondProofOrderU`, `secondProofElection`)**: For even $k = 2m$ and
   $N > (k + 1)^2$, candidates are pairs $(A, j)$ with $A \subseteq \mathrm{Fin}\;N$,
   $|A| = k + 1$, and $j \in A$. Each household $x \in \Omega = \{\pm 1\}^N$ has two voters $v_x$
   and $u_x$ who sort candidates through the two-level decision tree of Figure 1:
   - Check 1: prefer $x_j = +1$ over $x_j = -1$,
   - Check 2: prefer $x_j = \mathrm{Maj}_A(x)$ (i.e. $\mathrm{Maj}_A(x)\,x_j = +1$) over
     $\mathrm{Maj}_A(x)\,x_j = -1$,
   sorting candidates into the four blocks
   $$(-1, +1) \prec (-1, -1) \prec (+1, -1) \prec (+1, +1)$$
   labeled by $(x_j, \mathrm{Maj}_A(x))$, and breaking ties within each block by a fixed linear
   order $\sigma$ for $v_x$ and its reverse for $u_x$ (Check 3).
2. **Algebraic decision-tree trace and pairwise comparisons (`treeTrace`,
   `treeTrace_eq_one_of_blockScore_lt`, `treeTrace_eq_neg_one_of_blockScore_gt`,
   `treeTrace_eq_zero_of_blockScore_eq`, `secondProofElection_voteFraction_eq_cubeExpect_treeTrace`,
   `secondProofElection_voteFraction_eq_corr`, `secondProofElection_voteFraction`)**:
   The indicator polynomial
   $$\mathrm{treeTrace}((A, j), (B, \ell), x) =
     \frac{x_j - x_\ell}{2} + \frac{x_j + x_\ell}{2} \cdot \frac{\mathrm{Maj}_A(x) -
     \mathrm{Maj}_B(x)}{2}$$
   evaluates to $+1$, $-1$, or $0$ according to whether $(A, j)$ lands to the right of, to the
   left of, or in the same block as $(B, \ell)$ in Figure 1, yielding
   $$\frac{1}{n}|(A, j) \succ (B, \ell)| =
     \frac{1}{2} + \frac{\mathbb{E}[\mathrm{Maj}_A(x)\,x_\ell] -
       \mathbb{E}[\mathrm{Maj}_B(x)\,x_j]}{8} =
     \frac{1}{2} + \frac{\rho_k}{8} \cdot \bigl(\mathbf{1}[\ell \in A] -
       \mathbf{1}[j \in B]\bigr)$$
   where $\rho_k = \frac{1}{2^k} \binom{k}{k/2} = \mathrm{Real.centralBinomHalf}\;(k / 2)$.
3. **Conclusion of the second proof (`second_proof_committee_lower_bound`)**: Against any committee
   $S = \{(B_1, \ell_1), \dots, (B_r, \ell_r)\}$ of at most $k$ candidates, choosing
   $j \in \mathrm{Fin}\;N \setminus \bigcup_i B_i$ and a $(k + 1)$-element set
   $A \supseteq \{\ell_1, \dots, \ell_r, j\}$ produces a candidate $(A, j) \notin S$ satisfying
   $$\frac{1}{n}|(A, j) \succ (B_i, \ell_i)| = \frac{1}{2} + \frac{\rho_k}{8}$$
   for every $(B_i, \ell_i) \in S$.

## Main declarations

- `Papers.arxiv_2608_06872.SecondProofCandidate`,
  `Papers.arxiv_2608_06872.instFintypeSecondProofCandidate`,
  `Papers.arxiv_2608_06872.secondProofBlockScore`,
  `Papers.arxiv_2608_06872.secondProofOrderV`, `Papers.arxiv_2608_06872.secondProofOrderU`,
  `Papers.arxiv_2608_06872.secondProofElection`, `Papers.arxiv_2608_06872.rho`
- `Papers.arxiv_2608_06872.treeTrace`,
  `Papers.arxiv_2608_06872.treeTrace_eq_one_of_blockScore_lt`,
  `Papers.arxiv_2608_06872.treeTrace_eq_neg_one_of_blockScore_gt`,
  `Papers.arxiv_2608_06872.treeTrace_eq_zero_of_blockScore_eq`,
  `Papers.arxiv_2608_06872.secondProofElection_household_votes`
- `Papers.arxiv_2608_06872.secondProofElection_voteFraction_eq_cubeExpect_treeTrace`,
  `Papers.arxiv_2608_06872.secondProofElection_voteFraction_eq_corr`,
  `Papers.arxiv_2608_06872.secondProofElection_voteFraction`,
  `Papers.arxiv_2608_06872.second_proof_committee_lower_bound`

## Source correspondence

- `main.tex` (`arXiv:2608.06872v1`), Section 4 (`\label{sec:sp}`,
  lines 307–370) and `diagram.tex`:
  - Paragraph "Construction" & Figure 1 (`\label{fig:sorting-tree}`, lines 315–334):
    `SecondProofCandidate`, `secondProofBlockScore`, `secondProofBlockScore_values`,
    `secondProofOrderV`, `secondProofOrderU`, `secondProofElection`.
  - Paragraph "Comparisons" (lines 346–358):
    `rho`, `treeTrace`, `treeTrace_eq_one_of_blockScore_lt`,
    `treeTrace_eq_neg_one_of_blockScore_gt`, `treeTrace_eq_zero_of_blockScore_eq`,
    `secondProofElection_voteFraction_eq_cubeExpect_treeTrace`,
    `secondProofElection_voteFraction_eq_corr`, `secondProofElection_voteFraction`.
  - Paragraph "Conclusion" (lines 368–370):
    `second_proof_committee_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_06872

open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Candidates and Four-Block Decision-Tree Preferences (Section 4 & Figure 1) -/

section SecondProofConstruction

variable {N k : ℕ}

/-- The candidate type of the second proof (Section 4, line 316 of `arXiv:2608.06872v1`):
$$C := \{(A, j) : A \subseteq \mathrm{Fin}\;N,\ |A| = k + 1,\ j \in A\}.$$ -/
def SecondProofCandidate (N k : ℕ) : Type :=
  {p : Finset (Fin N) × Fin N // p.1.card = k + 1 ∧ p.2 ∈ p.1}

/-- Finite type instance on `SecondProofCandidate N k`. -/
instance instFintypeSecondProofCandidate (N k : ℕ) : Fintype (SecondProofCandidate N k) :=
  Subtype.fintype fun p : Finset (Fin N) × Fin N ↦ p.1.card = k + 1 ∧ p.2 ∈ p.1

/-- Decidable equality instance on `SecondProofCandidate N k`. -/
instance instDecidableEqSecondProofCandidate (N k : ℕ) :
    DecidableEq (SecondProofCandidate N k) :=
  inferInstanceAs (DecidableEq {p : Finset (Fin N) × Fin N // p.1.card = k + 1 ∧ p.2 ∈ p.1})

/-- The coordinate subset $A \subseteq \mathrm{Fin}\;N$ of a candidate $(A, j)$. -/
def SecondProofCandidate.set (a : SecondProofCandidate N k) : Finset (Fin N) :=
  a.1.1

/-- The designated coordinate $j \in A$ of a candidate $(A, j)$. -/
def SecondProofCandidate.coord (a : SecondProofCandidate N k) : Fin N :=
  a.1.2

/-- The coordinate subset $A$ of any candidate $(A, j)$ has cardinality $k + 1$. -/
theorem SecondProofCandidate.card_set (a : SecondProofCandidate N k) :
    a.set.card = k + 1 :=
  a.2.1

/-- The designated coordinate $j$ belongs to the candidate's coordinate subset $A$. -/
theorem SecondProofCandidate.coord_mem (a : SecondProofCandidate N k) :
    a.coord ∈ a.set :=
  a.2.2

@[ext]
theorem SecondProofCandidate.ext {a b : SecondProofCandidate N k}
    (hset : a.set = b.set) (hcoord : a.coord = b.coord) : a = b :=
  Subtype.ext (Prod.ext hset hcoord)

/-- Whenever $k + 1 \le N$, the candidate set `SecondProofCandidate N k` is nonempty. -/
theorem nonempty_secondProofCandidate {N k : ℕ} (hN : k + 1 ≤ N) :
    Nonempty (SecondProofCandidate N k) := by
  have h0 : 0 < N := by omega
  let j₀ : Fin N := ⟨0, h0⟩
  have hsub : ({j₀} : Finset (Fin N)).card ≤ k + 1 := by
    rw [Finset.card_singleton]
    omega
  have hle : k + 1 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact hN
  obtain ⟨A, hj₀A, hAcard⟩ := Finset.exists_superset_card_eq hsub hle
  exact ⟨⟨(A, j₀), hAcard, hj₀A (Finset.mem_singleton_self j₀)⟩⟩

/-- The decision-tree block score $2\,\sigma(x_j) + \sigma(x_j)\,\mathrm{Maj}_A(x)$ sorting each
candidate $a = (A, j)$ into one of the four ordered blocks of Figure 1 (`\label{fig:sorting-tree}`
in `diagram.tex`, lines 65–90, and Checks 1–2 on lines 326–330 of `arXiv:2608.06872v1`):
- Block $(-1, +1)$ ($\sigma(x_j) = -1, \mathrm{Maj}_A(x) = +1$, with $\mathrm{Maj}_A(x)\,x_j = -1$):
  score `-3`,
- Block $(-1, -1)$ ($\sigma(x_j) = -1, \mathrm{Maj}_A(x) = -1$, with $\mathrm{Maj}_A(x)\,x_j = +1$):
  score `-1`,
- Block $(+1, -1)$ ($\sigma(x_j) = +1, \mathrm{Maj}_A(x) = -1$, with $\mathrm{Maj}_A(x)\,x_j = -1$):
  score `+1`,
- Block $(+1, +1)$ ($\sigma(x_j) = +1, \mathrm{Maj}_A(x) = +1$, with $\mathrm{Maj}_A(x)\,x_j = +1$):
  score `+3`. -/
def secondProofBlockScore (a : SecondProofCandidate N k) (x : Ω[Fin N]) : ℝ :=
  2 * σ (x a.coord) + σ (x a.coord) * majOn a.set x

/-- Definitional unfolding of `secondProofBlockScore`. -/
theorem secondProofBlockScore_def (a : SecondProofCandidate N k) (x : Ω[Fin N]) :
    secondProofBlockScore a x = 2 * σ (x a.coord) + σ (x a.coord) * majOn a.set x :=
  rfl

/-- Exact evaluation of `secondProofBlockScore` on the four leaves $(-1, +1) \prec (-1, -1) \prec
(+1, -1) \prec (+1, +1)$ of the decision tree in Figure 1. -/
theorem secondProofBlockScore_values (a : SecondProofCandidate N k) (x : Ω[Fin N]) :
    (σ (x a.coord) = -1 ∧ majOn a.set x = 1 → secondProofBlockScore a x = -3) ∧
      (σ (x a.coord) = -1 ∧ majOn a.set x = -1 → secondProofBlockScore a x = -1) ∧
      (σ (x a.coord) = 1 ∧ majOn a.set x = -1 → secondProofBlockScore a x = 1) ∧
      (σ (x a.coord) = 1 ∧ majOn a.set x = 1 → secondProofBlockScore a x = 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rintro ⟨h1, h2⟩; rw [secondProofBlockScore_def, h1, h2]; norm_num)

/-- Two candidates $a = (A, j)$ and $b = (B, \ell)$ land in the same block of Figure 1 at $x \in
\Omega$ if and only if they tie on Check 1
($\sigma(x_j) = \sigma(x_\ell)$) and tie on Check 2 ($\mathrm{Maj}_A(x) = \mathrm{Maj}_B(x)$). -/
theorem secondProofBlockScore_eq_iff (a b : SecondProofCandidate N k) (x : Ω[Fin N]) :
    secondProofBlockScore a x = secondProofBlockScore b x ↔
      σ (x a.coord) = σ (x b.coord) ∧ majOn a.set x = majOn b.set x := by
  rw [secondProofBlockScore_def, secondProofBlockScore_def]
  rcases boolSign_eq_one_or_neg_one (x a.coord) with hxa | hxa <;>
    rcases boolSign_eq_one_or_neg_one (x b.coord) with hxb | hxb <;>
    rcases isBoolValued_majOn a.set x with hma | hma <;>
    rcases isBoolValued_majOn b.set x with hmb | hmb <;>
    rw [hxa, hxb, hma, hmb] <;> norm_num

/-- Linear preference order of household voter $v_x$ in Section 4 (lines 326–330 of
`arXiv:2608.06872v1`), ordering candidates first by the four-block decision tree of Checks 1–2
(`secondProofBlockScore`) and breaking ties within each block by the fixed linear order `σ₀`
(Check 3). -/
@[instance_reducible]
def secondProofOrderV (σ₀ : LinearOrder (SecondProofCandidate N k)) (x : Ω[Fin N]) :
    LinearOrder (SecondProofCandidate N k) :=
  let _ : LinearOrder (SecondProofCandidate N k) := σ₀
  LinearOrder.lift'
    (fun a : SecondProofCandidate N k ↦ toLex (secondProofBlockScore a x, a))
    (fun _ _ h ↦ (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

/-- Linear preference order of household voter $u_x$ in Section 4 (lines 326–330 of
`arXiv:2608.06872v1`), ordering candidates first by the four-block decision tree of Checks 1–2
(`secondProofBlockScore`) and breaking ties within each block by the reverse of `σ₀` (Check 3). -/
@[instance_reducible]
def secondProofOrderU (σ₀ : LinearOrder (SecondProofCandidate N k)) (x : Ω[Fin N]) :
    LinearOrder (SecondProofCandidate N k) :=
  let _ : LinearOrder (SecondProofCandidate N k) := σ₀
  LinearOrder.lift'
    (fun a : SecondProofCandidate N k ↦
      toLex (secondProofBlockScore a x, OrderDual.toDual a))
    (fun _ _ h ↦ OrderDual.toDual.injective (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

/-- The streamlined election of Section 4 (lines 315–334 of `arXiv:2608.06872v1`) on candidates
`SecondProofCandidate N k` and household voters `Ω[Fin N] × Bool` (`(x, false)` for $v_x$ and
`(x, true)` for $u_x$). -/
def secondProofElectionWithOrder (σ₀ : LinearOrder (SecondProofCandidate N k)) :
    Election (SecondProofCandidate N k) (Ω[Fin N] × Bool) where
  pref vf :=
    if vf.2 = false then secondProofOrderV σ₀ vf.1 else secondProofOrderU σ₀ vf.1

/-- Canonical specialization of `secondProofElectionWithOrder` using a well-ordering on
`SecondProofCandidate N k` as the fixed tie-breaking order $\sigma$ in Check 3. -/
def secondProofElection (N k : ℕ) :
    Election (SecondProofCandidate N k) (Ω[Fin N] × Bool) :=
  secondProofElectionWithOrder
    (IsWellOrder.linearOrder (WellOrderingRel (α := SecondProofCandidate N k)))

theorem secondProofElectionWithOrder_prefers_false
    (σ₀ : LinearOrder (SecondProofCandidate N k)) (x : Ω[Fin N])
    (a b : SecondProofCandidate N k) :
    (secondProofElectionWithOrder σ₀).Prefers (x, false) a b ↔
      secondProofBlockScore b x < secondProofBlockScore a x ∨
        (secondProofBlockScore b x = secondProofBlockScore a x ∧
          @LT.lt (SecondProofCandidate N k) σ₀.toLT b a) := by
  let _ : LinearOrder (SecondProofCandidate N k) := σ₀
  change toLex (secondProofBlockScore b x, b) < toLex (secondProofBlockScore a x, a) ↔ _
  exact Prod.Lex.lt_iff

theorem secondProofElectionWithOrder_prefers_true
    (σ₀ : LinearOrder (SecondProofCandidate N k)) (x : Ω[Fin N])
    (a b : SecondProofCandidate N k) :
    (secondProofElectionWithOrder σ₀).Prefers (x, true) a b ↔
      secondProofBlockScore b x < secondProofBlockScore a x ∨
        (secondProofBlockScore b x = secondProofBlockScore a x ∧
          @LT.lt (SecondProofCandidate N k) σ₀.toLT a b) := by
  let _ : LinearOrder (SecondProofCandidate N k) := σ₀
  change toLex (secondProofBlockScore b x, OrderDual.toDual b) <
    toLex (secondProofBlockScore a x, OrderDual.toDual a) ↔ _
  exact Prod.Lex.lt_iff

/-! ### 2. Algebraic Decision-Tree Trace and Pairwise Comparisons (Section 4, lines 346–358) -/

/-- The algebraic decision-tree trace expression (Section 4, line 352 of `arXiv:2608.06872v1`):
$$\frac{x_j - x_\ell}{2} + \frac{x_j + x_\ell}{2} \cdot
  \frac{\mathrm{Maj}_A(x) - \mathrm{Maj}_B(x)}{2}.$$ -/
def treeTrace (a b : SecondProofCandidate N k) (x : Ω[Fin N]) : ℝ :=
  (σ (x a.coord) - σ (x b.coord)) / 2 +
    ((σ (x a.coord) + σ (x b.coord)) / 2) * ((majOn a.set x - majOn b.set x) / 2)

/-- Definitional unfolding of `treeTrace`. -/
theorem treeTrace_def (a b : SecondProofCandidate N k) (x : Ω[Fin N]) :
    treeTrace a b x =
      (σ (x a.coord) - σ (x b.coord)) / 2 +
        ((σ (x a.coord) + σ (x b.coord)) / 2) * ((majOn a.set x - majOn b.set x) / 2) :=
  rfl

/-- `treeTrace a b x` evaluates to `+1` whenever candidate `a` lands to the right of (in a strictly
more preferred block than) candidate `b` in Figure 1 (`\label{fig:sorting-tree}`, line 353 of
`arXiv:2608.06872v1`). -/
theorem treeTrace_eq_one_of_blockScore_lt {a b : SecondProofCandidate N k} {x : Ω[Fin N]}
    (hlt : secondProofBlockScore b x < secondProofBlockScore a x) :
    treeTrace a b x = 1 := by
  rw [secondProofBlockScore_def, secondProofBlockScore_def] at hlt
  rw [treeTrace_def]
  rcases boolSign_eq_one_or_neg_one (x a.coord) with hxa | hxa <;>
    rcases boolSign_eq_one_or_neg_one (x b.coord) with hxb | hxb <;>
    rcases isBoolValued_majOn a.set x with hma | hma <;>
    rcases isBoolValued_majOn b.set x with hmb | hmb <;>
    rw [hxa, hxb, hma, hmb] at hlt ⊢ <;> linarith

/-- `treeTrace a b x` evaluates to `-1` whenever candidate `a` lands to the left of (in a strictly
less preferred block than) candidate `b` in Figure 1 (`\label{fig:sorting-tree}`, line 353 of
`arXiv:2608.06872v1`). -/
theorem treeTrace_eq_neg_one_of_blockScore_gt {a b : SecondProofCandidate N k} {x : Ω[Fin N]}
    (hgt : secondProofBlockScore a x < secondProofBlockScore b x) :
    treeTrace a b x = -1 := by
  rw [secondProofBlockScore_def, secondProofBlockScore_def] at hgt
  rw [treeTrace_def]
  rcases boolSign_eq_one_or_neg_one (x a.coord) with hxa | hxa <;>
    rcases boolSign_eq_one_or_neg_one (x b.coord) with hxb | hxb <;>
    rcases isBoolValued_majOn a.set x with hma | hma <;>
    rcases isBoolValued_majOn b.set x with hmb | hmb <;>
    rw [hxa, hxb, hma, hmb] at hgt ⊢ <;> linarith

/-- `treeTrace a b x` evaluates to `0` whenever candidates `a` and `b` land in the same block in
Figure 1 (`\label{fig:sorting-tree}`, line 353 of `arXiv:2608.06872v1`). -/
theorem treeTrace_eq_zero_of_blockScore_eq {a b : SecondProofCandidate N k} {x : Ω[Fin N]}
    (heq : secondProofBlockScore a x = secondProofBlockScore b x) :
    treeTrace a b x = 0 := by
  obtain ⟨hc, hm⟩ := (secondProofBlockScore_eq_iff a b x).mp heq
  rw [treeTrace_def, hc, hm]
  ring

/-- Household vote sum identity in `secondProofElectionWithOrder` (Section 4, lines 353–354 of
`arXiv:2608.06872v1`): for distinct candidates `a ≠ b` and any household `x : Ω[Fin N]`, the number
of votes won by `a` against `b` in household `x` equals `1 + treeTrace a b x`. -/
theorem secondProofElectionWithOrder_household_votes
    (σ₀ : LinearOrder (SecondProofCandidate N k)) {a b : SecondProofCandidate N k} (hne : a ≠ b)
    (x : Ω[Fin N]) :
    ((if (secondProofElectionWithOrder σ₀).Prefers (x, false) a b then (1 : ℝ) else 0) +
        (if (secondProofElectionWithOrder σ₀).Prefers (x, true) a b then (1 : ℝ) else 0)) =
      1 + treeTrace a b x := by
  let _ : LinearOrder (SecondProofCandidate N k) := σ₀
  simp only [secondProofElectionWithOrder_prefers_false,
    secondProofElectionWithOrder_prefers_true]
  rcases lt_trichotomy (secondProofBlockScore b x) (secondProofBlockScore a x) with
    hlt | heq | hgt
  · rw [treeTrace_eq_one_of_blockScore_lt hlt]
    simp [hlt]
  · rw [treeTrace_eq_zero_of_blockScore_eq heq.symm]
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hnba : ¬ b < a := lt_asymm hab
      simp [heq, hab, hnba]
    · have hnab : ¬ a < b := lt_asymm hba
      simp [heq, hba, hnab]
  · rw [treeTrace_eq_neg_one_of_blockScore_gt hgt]
    have hnl : ¬ secondProofBlockScore b x < secondProofBlockScore a x := not_lt.mpr hgt.le
    have hne_sc : secondProofBlockScore b x ≠ secondProofBlockScore a x := hgt.ne'
    simp [hnl, hne_sc]

/-- **Decision-tree expectation formula for pairwise vote fraction (Section 4, line 354 of
`arXiv:2608.06872v1`)**:
For any distinct candidates $a = (A, j)$ and $b = (B, \ell)$,
$$\frac{1}{n}|(A, j) \succ (B, \ell)| =
  \frac{1}{2} + \frac{1}{2}\,\mathbb{E}_{x \in \Omega}\left[
    \frac{x_j - x_\ell}{2} + \frac{x_j + x_\ell}{2} \cdot
      \frac{\mathrm{Maj}_A(x) - \mathrm{Maj}_B(x)}{2}\right].$$ -/
theorem secondProofElectionWithOrder_voteFraction_eq_cubeExpect_treeTrace
    (σ₀ : LinearOrder (SecondProofCandidate N k)) {a b : SecondProofCandidate N k} (hne : a ≠ b) :
    (secondProofElectionWithOrder σ₀).voteFraction a b =
      1 / 2 + (1 / 2 : ℝ) * cubeExpect (treeTrace a b) := by
  let E := secondProofElectionWithOrder σ₀
  have hcardΩ : (Fintype.card Ω[Fin N] : ℝ) = (2 : ℝ) ^ N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hcardV : (Fintype.card (Ω[Fin N] × Bool) : ℝ) = 2 * (2 : ℝ) ^ N := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, hcardΩ, Nat.cast_ofNat, mul_comm]
  have hcount :
      (E.prefCount a b : ℝ) =
        ∑ x : Ω[Fin N],
          ((if E.Prefers (x, false) a b then (1 : ℝ) else 0) +
            (if E.Prefers (x, true) a b then (1 : ℝ) else 0)) := by
    rw [Election.prefCount_def, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool (fun flag : Bool ↦ ((if E.Prefers (x, flag) a b then 1 else 0 : ℕ) : ℝ)),
      add_comm]
    congr 1 <;> split_ifs <;> norm_num
  have hsum :
      (E.prefCount a b : ℝ) = (2 : ℝ) ^ N + ∑ x : Ω[Fin N], treeTrace a b x := by
    rw [hcount]
    change (∑ x : Ω[Fin N],
        ((if (secondProofElectionWithOrder σ₀).Prefers (x, false) a b then (1 : ℝ) else 0) +
          (if (secondProofElectionWithOrder σ₀).Prefers (x, true) a b then (1 : ℝ) else 0))) = _
    simp_rw [secondProofElectionWithOrder_household_votes σ₀ hne]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardΩ]
  have huniv :
      (∑ x ∈ @Finset.univ Ω[Fin N] BooleanFunction.instFintypeBoolCube, treeTrace a b x) =
        ∑ x : Ω[Fin N], treeTrace a b x := by
    congr 1
    ext x
    simp [@Finset.mem_univ _ Pi.instFintype,
      @Finset.mem_univ _ BooleanFunction.instFintypeBoolCube]
  have h2N : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  rw [Election.voteFraction_def, hcardV, hsum, cubeExpect_def, Fintype.card_fin, huniv]
  field_simp [h2N]

/-- Decision-tree expectation formula for `secondProofElection N k` (line 354 of
`arXiv:2608.06872v1`). -/
theorem secondProofElection_voteFraction_eq_cubeExpect_treeTrace
    {a b : SecondProofCandidate N k} (hne : a ≠ b) :
    (secondProofElection N k).voteFraction a b =
      1 / 2 + (1 / 2 : ℝ) * cubeExpect (treeTrace a b) :=
  secondProofElectionWithOrder_voteFraction_eq_cubeExpect_treeTrace _ hne

/-- The majority correlation parameter $\rho_k = \frac{1}{2^k} \binom{k}{k/2} =
\mathrm{Real.centralBinomHalf}\;(k / 2)$ from Section 4 (line 349 of `arXiv:2608.06872v1`). -/
def rho (k : ℕ) : ℝ :=
  Real.centralBinomHalf (k / 2)

/-- Definitional unfolding of `rho`. -/
theorem rho_def (k : ℕ) : rho k = Real.centralBinomHalf (k / 2) :=
  rfl

/-- For even $k = 2m$, $\rho_k = \mathrm{Real.centralBinomHalf}\;m = \binom{k}{k/2} / 2^k$. -/
theorem rho_two_mul (m : ℕ) :
    rho (2 * m) = Real.centralBinomHalf m := by
  rw [rho_def, Nat.mul_div_right m zero_lt_two]

/-- Explicit binomial form $\rho_k = \binom{k}{k/2} / 2^k$ for even $k = 2m$ (line 349 of
`arXiv:2608.06872v1`). -/
theorem rho_eq_choose_div_two_pow {k m : ℕ} (hk : k = 2 * m) :
    rho k = (k.choose (k / 2) : ℝ) / (2 : ℝ) ^ k := by
  subst hk
  rw [rho_two_mul, Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
    Nat.mul_div_right m zero_lt_two, pow_mul]
  norm_num

/-- For even $k = 2m$ and any candidate $a = (A, j) \in \mathrm{SecondProofCandidate}\;N\;k$,
$\mathbb{E}[\mathrm{Maj}_A(x)\,\sigma(x_j)] = \rho_k$ (line 349 of `arXiv:2608.06872v1`). -/
theorem cubeExpect_majOn_self_coord_eq_rho {k m : ℕ} (hk : k = 2 * m)
    (a : SecondProofCandidate N k) :
    cubeExpect (fun x : Ω[Fin N] ↦ majOn a.set x * σ (x a.coord)) = rho k := by
  have hcard : a.set.card = 2 * m + 1 := by
    rw [a.card_set, hk]
  rw [cubeExpect_majOn_mul_boolSign_of_mem hcard a.coord_mem, hk, rho_two_mul]

/-- **Correlation difference formula for pairwise vote fraction (Section 4, line 356 of
`arXiv:2608.06872v1`)**:
For even $k = 2m$ and any distinct candidates $a = (A, j)$ and $b = (B, \ell)$,
$$\frac{1}{n}|(A, j) \succ (B, \ell)| =
  \frac{1}{2} + \frac{\mathbb{E}[\mathrm{Maj}_A(x)\,\sigma(x_\ell)] -
    \mathbb{E}[\mathrm{Maj}_B(x)\,\sigma(x_j)]}{8}.$$ -/
theorem secondProofElection_voteFraction_eq_corr {k m : ℕ} (hk : k = 2 * m)
    {a b : SecondProofCandidate N k} (hne : a ≠ b) :
    (secondProofElection N k).voteFraction a b =
      1 / 2 +
        (cubeExpect (fun x : Ω[Fin N] ↦ majOn a.set x * σ (x b.coord)) -
          cubeExpect (fun x : Ω[Fin N] ↦ majOn b.set x * σ (x a.coord))) / 8 := by
  rw [secondProofElection_voteFraction_eq_cubeExpect_treeTrace hne]
  have hexpand :
      treeTrace a b =
        fun x : Ω[Fin N] ↦
          ((1 / 2 : ℝ) * σ (x a.coord) - (1 / 2 : ℝ) * σ (x b.coord)) +
            ((1 / 4 : ℝ) * (majOn a.set x * σ (x a.coord)) -
              (1 / 4 : ℝ) * (majOn b.set x * σ (x b.coord))) +
            ((1 / 4 : ℝ) * (majOn a.set x * σ (x b.coord)) -
              (1 / 4 : ℝ) * (majOn b.set x * σ (x a.coord))) := by
    funext x
    rw [treeTrace_def]
    ring
  have hxa0 : cubeExpect (fun x : Ω[Fin N] ↦ σ (x a.coord)) = 0 := by
    have hfl := cubeExpect_flipCoord a.coord (fun x : Ω[Fin N] ↦ σ (x a.coord))
    simp only [flipCoord_same, boolSign_not, cubeExpect_neg] at hfl
    linarith
  have hxb0 : cubeExpect (fun x : Ω[Fin N] ↦ σ (x b.coord)) = 0 := by
    have hfl := cubeExpect_flipCoord b.coord (fun x : Ω[Fin N] ↦ σ (x b.coord))
    simp only [flipCoord_same, boolSign_not, cubeExpect_neg] at hfl
    linarith
  have ha_self := cubeExpect_majOn_self_coord_eq_rho hk a
  have hb_self := cubeExpect_majOn_self_coord_eq_rho hk b
  rw [hexpand, cubeExpect_add, cubeExpect_add, cubeExpect_sub, cubeExpect_sub, cubeExpect_sub,
    cubeExpect_smul, cubeExpect_smul, cubeExpect_smul, cubeExpect_smul, cubeExpect_smul,
    cubeExpect_smul, hxa0, hxb0, ha_self, hb_self]
  ring

/-- **Indicator comparison formula in `secondProofElection` (Section 4, lines 346–348 of
`arXiv:2608.06872v1`)**:
For even $k = 2m$ and any distinct candidates $a = (A, j)$ and $b = (B, \ell)$,
$$\frac{1}{n}|(A, j) \succ (B, \ell)| =
  \frac{1}{2} + \frac{\rho_k}{8} \cdot
    \bigl(\mathbf{1}[\ell \in A] - \mathbf{1}[j \in B]\bigr).$$ -/
theorem secondProofElection_voteFraction {k m : ℕ} (hk : k = 2 * m)
    {a b : SecondProofCandidate N k} (hne : a ≠ b) :
    (secondProofElection N k).voteFraction a b =
      1 / 2 +
        (rho k / 8) *
          ((if b.coord ∈ a.set then (1 : ℝ) else 0) -
            (if a.coord ∈ b.set then (1 : ℝ) else 0)) := by
  have ha_card : a.set.card = 2 * m + 1 := by rw [a.card_set, hk]
  have hb_card : b.set.card = 2 * m + 1 := by rw [b.card_set, hk]
  have hrho : rho k = Real.centralBinomHalf m := by rw [hk, rho_two_mul]
  rw [secondProofElection_voteFraction_eq_corr hk hne,
    cubeExpect_majOn_mul_boolSign ha_card b.coord,
    cubeExpect_majOn_mul_boolSign hb_card a.coord, hrho]
  split_ifs <;> ring

/-- **Conclusion of the Second Proof (Section 4, lines 368–370 of `arXiv:2608.06872v1`)**:
For even $k = 2m$ and $N > k(k + 1)$ (in particular when $N > (k + 1)^2$), for every committee
$S$ of at most $k$ candidates (`S.card ≤ k`), there exists a candidate $a = (A, j) \notin S$ such
that for every $b = (B_i, \ell_i) \in S$,
$$\frac{1}{n}|(A, j) \succ (B_i, \ell_i)| = \frac{1}{2} + \frac{\rho_k}{8} =
  \frac{1}{2} + \frac{\mathrm{Real.centralBinomHalf}\;m}{8}.$$ -/
theorem second_proof_committee_lower_bound {N k m : ℕ} (hk : k = 2 * m)
    (hN : k * (k + 1) < N) (S : Finset (SecondProofCandidate N k)) (hS : S.card ≤ k) :
    ∃ a : SecondProofCandidate N k, a ∉ S ∧
      ∀ b ∈ S,
        (secondProofElection N k).voteFraction a b = 1 / 2 + rho k / 8 := by
  -- Step 1: Choose `j ∈ Fin N \ ⋃_{(B, ℓ) ∈ S} B` since `|⋃_{(B, ℓ) ∈ S} B| ≤ k(k + 1) < N`.
  let unionB : Finset (Fin N) := S.biUnion SecondProofCandidate.set
  have hunion_card : unionB.card < N := by
    calc unionB.card
      _ ≤ ∑ b ∈ S, b.set.card := Finset.card_biUnion_le
      _ = ∑ _b ∈ S, (k + 1) := Finset.sum_congr rfl fun b _ ↦ b.card_set
      _ = S.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) hS
      _ < N := hN
  have hnonempty : ((Finset.univ : Finset (Fin N)) \ unionB).Nonempty :=
    Finset.nonempty_of_ne_empty fun h ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
  obtain ⟨j, hj⟩ := hnonempty
  have hj_not_union : j ∉ unionB := (Finset.mem_sdiff.mp hj).2
  have hj_not_B : ∀ b ∈ S, j ∉ b.set := fun b hb hjB ↦
    hj_not_union (Finset.mem_biUnion.mpr ⟨b, hb, hjB⟩)
  -- Step 2: Extend `{b.coord | b ∈ S} ∪ {j}` (of size ≤ k + 1 ≤ N) to `A ⊆ Fin N` of size `k + 1`.
  let seeds : Finset (Fin N) := insert j (S.image SecondProofCandidate.coord)
  have hseeds_card : seeds.card ≤ k + 1 := by
    calc seeds.card
      _ ≤ (S.image SecondProofCandidate.coord).card + 1 := Finset.card_insert_le _ _
      _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ k + 1 := Nat.add_le_add_right hS 1
  have hk1_le_N : k + 1 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · omega
    · nlinarith
  obtain ⟨A, hseedsA, hAcard⟩ := Finset.exists_superset_card_eq hseeds_card hk1_le_N
  have hjA : j ∈ A := hseedsA (Finset.mem_insert_self j _)
  have hcoordA : ∀ b ∈ S, b.coord ∈ A := fun b hb ↦
    hseedsA (Finset.mem_insert_of_mem (Finset.mem_image_of_mem SecondProofCandidate.coord hb))
  -- Step 3: Form candidate `a = (A, j)` and verify `a ∉ S` and exact pairwise vote fraction.
  let a : SecondProofCandidate N k := ⟨(A, j), hAcard, hjA⟩
  have ha_notMem : a ∉ S := fun haS ↦ hj_not_B a haS a.coord_mem
  refine ⟨a, ha_notMem, fun b hbS ↦ ?_⟩
  have hne : a ≠ b := fun hEq ↦ ha_notMem (hEq ▸ hbS)
  rw [secondProofElection_voteFraction hk hne]
  have hb_in_a : b.coord ∈ a.set := hcoordA b hbS
  have ha_not_in_b : a.coord ∉ b.set := hj_not_B b hbS
  simp [hb_in_a, ha_not_in_b]

end SecondProofConstruction

end Papers.arxiv_2608_06872
