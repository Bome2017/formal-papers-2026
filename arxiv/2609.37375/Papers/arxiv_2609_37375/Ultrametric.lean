module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Papers.arxiv_2609_37375.Bures
public import Papers.arxiv_2609_37375.ConvergenceExponent

/-!
# The History Ultrametric and Completeness of the Quotient History Space

This module formalizes Definition 5.1, Theorem 5.2, and Theorem 5.3 of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `RecordFamily.consistencyRate_eq_bures`, `sectorUltrametric`, `sectorUltrametricQuotient`,
  `RecordFamily.consistencyRate_self`, `RecordFamily.consistencyRate_comm`,
  `RecordFamily.consistencyRate_nonneg`, `RecordFamily.consistencyRate_le_one`,
  `RecordFamily.consistencyRate_ultrametric`, `RecordFamily.consistencyRate_eq_sectorUltrametric`,
  `RecordFamily.consistencyRate_eq_sectorUltrametricQuotient`: the consistency rate
  pseudo-ultrametric and its coincidence with the gauge-invariant sector metric $\tilde{d}$
  (Definition 5.1 and Theorem 5.2).
* `RecordFamily.DeltaEquiv`, `RecordFamily.deltaSetoid`, `HistoryQuotient`,
  `HistoryQuotient.instMetricSpace`, `HistoryQuotient.dist_ultrametric`,
  `RecordFamily.stepDefect_chain_bound`, `pastedHistory`,
  `RecordFamily.exists_limit_of_fast_cauchy`, `HistoryQuotient.instCompleteSpace`,
  `historyQuotient_complete`: completeness of the quotient history space
  $(\widehat{\mathscr{H}}, \delta)$ by explicit block pasting without compactness of $X$ or
  continuity of $r$ (Theorem 5.3).

## Source correspondence

* Section 5, Definition 5.1, Theorem 5.2
  (`\label{thm:ultrametric}`, Equation `\eqref{eq:delta-is-td}`), and Theorem 5.3
  (`\label{thm:complete}`, Equations `\eqref{eq:fast}`--`\eqref{eq:subsequence-convergence}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma cast_succ_pos (m : ℕ) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos m

private lemma rpow_neg_le_rpow_neg_of_le (m : ℕ) {q p : ℝ} (hqp : q ≤ p) :
    ((m + 1 : ℕ) : ℝ) ^ (-p) ≤ ((m + 1 : ℕ) : ℝ) ^ (-q) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) (neg_le_neg hqp)

/-! ### 1. The History Ultrametric and Gauge-Invariant Sector Metric -/

/-- Bures-distance expression for the consistency rate. -/
theorem RecordFamily.consistencyRate_eq_bures (r : RecordFamily X H) (Ω Θ : History X) :
    r.consistencyRate Ω Θ =
      convergenceExponent (fun m => (buresDist (r.vec (Ω m)) (r.vec (Θ m))) ^ 2 / 2) := by
  rw [RecordFamily.consistencyRate_def]; congr 1; ext m
  exact r.stepDefect_eq_half_buresDist_sq Ω Θ m

/-- The gauge-invariant sector ultrametric $\tilde{d}(R, R') =
\mathcal{E}(\{1 - |\langle r_m, r'_m\rangle|\}_m)$ on unit-vector record sequences. -/
noncomputable def sectorUltrametric (R R' : RecordSeq H) : ℝ :=
  convergenceExponent (fun m => 1 - ‖⟪R.vec m, R'.vec m⟫‖)

@[simp]
theorem sectorUltrametric_self (R : RecordSeq H) : sectorUltrametric R R = 0 :=
  convergenceExponent_eq_zero_of_summable (weakEquiv_refl R)

theorem sectorUltrametric_comm (R R' : RecordSeq H) :
    sectorUltrametric R R' = sectorUltrametric R' R := by
  unfold sectorUltrametric; congr 1; ext m; rw [norm_inner_symm]

theorem sectorUltrametric_nonneg (R R' : RecordSeq H) : 0 ≤ sectorUltrametric R R' :=
  convergenceExponent_nonneg _

theorem sectorUltrametric_le_one (R R' : RecordSeq H) : sectorUltrametric R R' ≤ 1 := by
  refine convergenceExponent_le_one (fun m => ?_) ⟨1, fun m => ?_⟩
  · have := pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m)
    rw [pureFidelity_def] at this; linarith
  · linarith [norm_nonneg ⟪R.vec m, R'.vec m⟫]

private lemma recordSeq_defect_nonneg (R R' : RecordSeq H) (m : ℕ) :
    0 ≤ 1 - ‖⟪R.vec m, R'.vec m⟫‖ := by
  have := pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m)
  rw [pureFidelity_def] at this; linarith

theorem sectorUltrametric_ultrametric (R R' R'' : RecordSeq H) :
    sectorUltrametric R R'' ≤ max (sectorUltrametric R R') (sectorUltrametric R' R'') := by
  have ha_bdd : ∃ C, ∀ m, 1 - ‖⟪R.vec m, R'.vec m⟫‖ ≤ C :=
    ⟨1, fun m => by linarith [norm_nonneg ⟪R.vec m, R'.vec m⟫]⟩
  have hb_bdd : ∃ C, ∀ m, 1 - ‖⟪R'.vec m, R''.vec m⟫‖ ≤ C :=
    ⟨1, fun m => by linarith [norm_nonneg ⟪R'.vec m, R''.vec m⟫]⟩
  have hsum_bdd : ∃ C, ∀ m,
      2 * ((1 - ‖⟪R.vec m, R'.vec m⟫‖) + (1 - ‖⟪R'.vec m, R''.vec m⟫‖)) ≤ C :=
    ⟨4, fun m => by
      linarith [norm_nonneg ⟪R.vec m, R'.vec m⟫, norm_nonneg ⟪R'.vec m, R''.vec m⟫]⟩
  calc
    sectorUltrametric R R''
      ≤ convergenceExponent (fun m =>
          2 * ((1 - ‖⟪R.vec m, R'.vec m⟫‖) + (1 - ‖⟪R'.vec m, R''.vec m⟫‖))) :=
        convergenceExponent_mono (recordSeq_defect_nonneg R R'')
          (fun m => one_sub_pureFidelity_le_two_add (R.norm_vec m) (R'.norm_vec m) (R''.norm_vec m))
          hsum_bdd
    _ = convergenceExponent (fun m =>
          (1 - ‖⟪R.vec m, R'.vec m⟫‖) + (1 - ‖⟪R'.vec m, R''.vec m⟫‖)) :=
        convergenceExponent_const_mul (by norm_num)
    _ ≤ max (sectorUltrametric R R') (sectorUltrametric R' R'') :=
        convergenceExponent_add_le_max (recordSeq_defect_nonneg R R')
          (recordSeq_defect_nonneg R' R'') ha_bdd hb_bdd

theorem sectorUltrametric_eq_zero_of_weakEquiv {R R' : RecordSeq H} (h : WeakEquiv R R') :
    sectorUltrametric R R' = 0 := convergenceExponent_eq_zero_of_summable h

/-- Congruence principle for any symmetric nonnegative function satisfying the strong triangle
inequality modulo its zero-distance relation. -/
theorem congr_of_ultrametric_zero {α : Type*} {d : α → α → ℝ}
    (hcomm : ∀ x y, d x y = d y x) (hnn : ∀ x y, 0 ≤ d x y)
    (hult : ∀ x y z, d x z ≤ max (d x y) (d y z)) {x₁ x₂ y₁ y₂ : α}
    (hx : d x₁ x₂ = 0) (hy : d y₁ y₂ = 0) : d x₁ y₁ = d x₂ y₂ := by
  have hle : ∀ a₁ a₂ b₁ b₂, d a₁ a₂ = 0 → d b₂ b₁ = 0 → d a₁ b₁ ≤ d a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    refine le_trans (hult a₁ a₂ b₁) ?_
    rw [ha, max_eq_right (hnn _ _)]
    refine le_trans (hult a₂ b₂ b₁) ?_
    rw [hb, max_eq_left (hnn _ _)]
  exact le_antisymm (hle x₁ x₂ y₁ y₂ hx (by rw [hcomm, hy]))
    (hle x₂ x₁ y₂ y₁ (by rw [hcomm, hx]) hy)

theorem sectorUltrametric_congr {R₁ R₂ R₁' R₂' : RecordSeq H}
    (h₁ : WeakEquiv R₁ R₁') (h₂ : WeakEquiv R₂ R₂') :
    sectorUltrametric R₁ R₂ = sectorUltrametric R₁' R₂' :=
  congr_of_ultrametric_zero sectorUltrametric_comm sectorUltrametric_nonneg
    sectorUltrametric_ultrametric (sectorUltrametric_eq_zero_of_weakEquiv h₁)
    (sectorUltrametric_eq_zero_of_weakEquiv h₂)

/-- The gauge-invariant sector ultrametric $\tilde{d}$ descended to weak equivalence classes of
unit-vector record sequences. -/
noncomputable def sectorUltrametricQuotient :
    Quotient (weakEquivSetoid H) → Quotient (weakEquivSetoid H) → ℝ :=
  Quotient.lift₂ sectorUltrametric fun _ _ _ _ h₁ h₂ => sectorUltrametric_congr h₁ h₂

@[simp]
theorem sectorUltrametricQuotient_mk (R R' : RecordSeq H) :
    sectorUltrametricQuotient ⟦R⟧ ⟦R'⟧ = sectorUltrametric R R' := rfl

namespace RecordFamily

variable (r : RecordFamily X H)

/-- Self-consistency rate vanishes: $\delta(\boldsymbol{\Omega}, \boldsymbol{\Omega}) = 0$. -/
@[simp]
theorem consistencyRate_self (Ω : History X) : r.consistencyRate Ω Ω = 0 :=
  sectorUltrametric_self (r.recordSeq Ω)

/-- Symmetry of the consistency rate. -/
theorem consistencyRate_comm (Ω Θ : History X) :
    r.consistencyRate Ω Θ = r.consistencyRate Θ Ω :=
  sectorUltrametric_comm (r.recordSeq Ω) (r.recordSeq Θ)

/-- Nonnegativity of the consistency rate. -/
theorem consistencyRate_nonneg (Ω Θ : History X) : 0 ≤ r.consistencyRate Ω Θ :=
  convergenceExponent_nonneg _

/-- Upper bound on the consistency rate. -/
theorem consistencyRate_le_one (Ω Θ : History X) : r.consistencyRate Ω Θ ≤ 1 :=
  convergenceExponent_le_one (r.stepDefect_nonneg Ω Θ) ⟨1, r.stepDefect_le_one Ω Θ⟩

/-- Strong triangle (ultrametric) inequality for the consistency rate. -/
theorem consistencyRate_ultrametric (Ω Θ Ξ : History X) :
    r.consistencyRate Ω Ξ ≤ max (r.consistencyRate Ω Θ) (r.consistencyRate Θ Ξ) :=
  sectorUltrametric_ultrametric (r.recordSeq Ω) (r.recordSeq Θ) (r.recordSeq Ξ)

/-- Identification of the consistency rate with the gauge-invariant sector metric. -/
theorem consistencyRate_eq_sectorUltrametric (Ω Θ : History X) :
    r.consistencyRate Ω Θ = sectorUltrametric (r.recordSeq Ω) (r.recordSeq Θ) := rfl

/-- Quotient form of the identification between consistency rate and sector metric. -/
theorem consistencyRate_eq_sectorUltrametricQuotient (Ω Θ : History X) :
    r.consistencyRate Ω Θ = sectorUltrametricQuotient ⟦r.recordSeq Ω⟧ ⟦r.recordSeq Θ⟧ := rfl

/-! ### 2. Quotient Space $\widehat{\mathscr{H}} = X^\infty / {\equiv_\delta}$ and Completeness -/

/-- The zero-consistency-rate equivalence relation $\boldsymbol{\Omega} \equiv_\delta
\boldsymbol{\Theta} \iff \delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 0$. -/
def DeltaEquiv (Ω Θ : History X) : Prop := r.consistencyRate Ω Θ = 0

theorem deltaEquiv_refl (Ω : History X) : r.DeltaEquiv Ω Ω := r.consistencyRate_self Ω

theorem deltaEquiv_symm {Ω Θ : History X} (h : r.DeltaEquiv Ω Θ) : r.DeltaEquiv Θ Ω := by
  unfold DeltaEquiv at h ⊢; rw [r.consistencyRate_comm, h]

theorem deltaEquiv_trans {Ω Θ Ξ : History X}
    (h₁ : r.DeltaEquiv Ω Θ) (h₂ : r.DeltaEquiv Θ Ξ) : r.DeltaEquiv Ω Ξ := by
  unfold DeltaEquiv at h₁ h₂ ⊢
  refine le_antisymm ?_ (r.consistencyRate_nonneg Ω Ξ)
  calc
    r.consistencyRate Ω Ξ
      ≤ max (r.consistencyRate Ω Θ) (r.consistencyRate Θ Ξ) := r.consistencyRate_ultrametric Ω Θ Ξ
    _ = 0 := by rw [h₁, h₂, max_self]

theorem deltaEquiv_equivalence : Equivalence r.DeltaEquiv :=
  ⟨r.deltaEquiv_refl, r.deltaEquiv_symm, r.deltaEquiv_trans⟩

/-- The `Setoid` on `History X` induced by $\equiv_\delta$. -/
def deltaSetoid : Setoid (History X) := ⟨r.DeltaEquiv, r.deltaEquiv_equivalence⟩

theorem consistencyRate_congr {Ω₁ Ω₂ Θ₁ Θ₂ : History X}
    (hΩ : r.DeltaEquiv Ω₁ Ω₂) (hΘ : r.DeltaEquiv Θ₁ Θ₂) :
    r.consistencyRate Ω₁ Θ₁ = r.consistencyRate Ω₂ Θ₂ :=
  congr_of_ultrametric_zero r.consistencyRate_comm r.consistencyRate_nonneg
    r.consistencyRate_ultrametric hΩ hΘ

end RecordFamily

/-- The quotient space $\widehat{\mathscr{H}} = X^\infty / {\equiv_\delta}$ of histories modulo
zero consistency rate. -/
abbrev HistoryQuotient (r : RecordFamily X H) : Type _ := Quotient r.deltaSetoid

namespace HistoryQuotient

variable {r : RecordFamily X H}

noncomputable instance instDist (r : RecordFamily X H) : Dist (HistoryQuotient r) where
  dist := Quotient.lift₂ r.consistencyRate fun _ _ _ _ h₁ h₂ => r.consistencyRate_congr h₁ h₂

@[simp]
theorem dist_mk (r : RecordFamily X H) (Ω Θ : History X) :
    dist (⟦Ω⟧ : HistoryQuotient r) ⟦Θ⟧ = r.consistencyRate Ω Θ := rfl

/-- Strong triangle (ultrametric) inequality on $\widehat{\mathscr{H}}$. -/
theorem dist_ultrametric (x y z : HistoryQuotient r) :
    dist x z ≤ max (dist x y) (dist y z) := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact r.consistencyRate_ultrametric _ _ _

theorem dist_nonneg' (x y : HistoryQuotient r) : 0 ≤ dist x y := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact r.consistencyRate_nonneg _ _

theorem dist_le_one (x y : HistoryQuotient r) : dist x y ≤ 1 := by
  induction x using Quotient.ind; induction y using Quotient.ind; exact r.consistencyRate_le_one _ _

noncomputable instance instMetricSpace (r : RecordFamily X H) :
    MetricSpace (HistoryQuotient r) where
  dist_self x := by induction x using Quotient.ind; exact r.consistencyRate_self _
  dist_comm x y := by
    induction x using Quotient.ind; induction y using Quotient.ind; exact r.consistencyRate_comm _ _
  dist_triangle x y z := by
    linarith [dist_ultrametric x y z, max_le_add_of_nonneg (dist_nonneg' x y) (dist_nonneg' y z)]
  eq_of_dist_eq_zero {x y} h := by
    induction x using Quotient.ind; induction y using Quotient.ind; exact Quotient.sound h

end HistoryQuotient

private lemma stepDefect_chain_bound_aux (r : RecordFamily X H) (Ω : ℕ → History X)
    (d : ℕ) : ∀ k m : ℕ,
    r.stepDefect (Ω (k + d)) (Ω k) m ≤
      ∑ j ∈ Finset.Ico k (k + d),
        (2 : ℝ) ^ (j - k + 1) * r.stepDefect (Ω j) (Ω (j + 1)) m := by
  induction d with
  | zero => intro k m; simp
  | succ d ih =>
    intro k m
    have h1 : k + (d + 1) = (k + 1) + d := by omega
    have hq := r.stepDefect_quasi_subadditive (Ω (k + (d + 1))) (Ω (k + 1)) (Ω k) m
    rw [r.stepDefect_comm (Ω (k + 1)) (Ω k) m] at hq
    have hih := ih (k + 1) m; rw [← h1] at hih
    have hsplit : Finset.Ico k (k + (d + 1)) = insert k (Finset.Ico (k + 1) (k + (d + 1))) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsum_eq : (2 : ℝ) * (∑ j ∈ Finset.Ico (k + 1) (k + (d + 1)),
        (2 : ℝ) ^ (j - (k + 1) + 1) * r.stepDefect (Ω j) (Ω (j + 1)) m) =
        ∑ j ∈ Finset.Ico (k + 1) (k + (d + 1)),
          (2 : ℝ) ^ (j - k + 1) * r.stepDefect (Ω j) (Ω (j + 1)) m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hexp : j - k + 1 = (j - (k + 1) + 1) + 1 := by omega
      rw [hexp, pow_add, pow_one]; ring
    have hk0 : k - k + 1 = 1 := by omega
    rw [hk0, pow_one, ← hsum_eq]; linarith

/-- Iterated quasi-subadditivity chaining bound along a sequence of histories. -/
theorem RecordFamily.stepDefect_chain_bound (r : RecordFamily X H) (Ω : ℕ → History X)
    {k l : ℕ} (hkl : k ≤ l) (m : ℕ) :
    r.stepDefect (Ω l) (Ω k) m ≤
      ∑ j ∈ Finset.Ico k l, (2 : ℝ) ^ (j - k + 1) * r.stepDefect (Ω j) (Ω (j + 1)) m := by
  have hd : k + (l - k) = l := Nat.add_sub_of_le hkl
  simpa [hd] using stepDefect_chain_bound_aux r Ω (l - k) k m

theorem sum_Ico_le_of_summable {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) (hs : Summable g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ a b : ℕ, M ≤ a → a ≤ b → ∑ m ∈ Finset.Ico a b, g m ≤ ε := by
  rcases Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat ε hε with ⟨M, hM⟩
  refine ⟨M, fun a b ha hab => ?_⟩
  have hdist : dist (∑ m ∈ Finset.range a, g m) (∑' m, g m) < ε := hM a ha
  rw [Real.dist_eq] at hdist
  have hsub : (∑' m, g m) - (∑ m ∈ Finset.range a, g m) ≤ ε :=
    le_trans (le_abs_self _) (le_of_lt (by rwa [abs_sub_comm] at hdist))
  have hadd : (∑ m ∈ Finset.range a, g m) + (∑ m ∈ Finset.Ico a b, g m) ≤ ∑' m, g m := by
    rw [Finset.sum_range_add_sum_Ico g hab]; exact hs.sum_le_tsum (Finset.range b) fun m _ => hg m
  linarith

theorem sum_Ico_block_decomposition (N : ℕ → ℕ) (hN : Monotone N)
    (g : ℕ → ℝ) (k L : ℕ) (hkL : k ≤ L) :
    ∑ m ∈ Finset.Ico (N k) (N L), g m =
      ∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)), g m := by
  induction L, hkL using Nat.le_induction with
  | base => simp
  | succ L hkL ih =>
    rw [Finset.sum_Ico_succ_top hkL, ← ih,
      Finset.sum_Ico_consecutive g (hN hkL) (hN (Nat.le_succ L))]

private lemma block_chain_double_sum_eq (N : ℕ → ℕ) (hN : Monotone N)
    (f : ℕ → ℕ → ℝ) (k L : ℕ) (hkL : k ≤ L) :
    (∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)),
      ∑ j ∈ Finset.Ico k l, f j m) =
    ∑ j ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N (j + 1)) (N L), f j m := by
  induction L, hkL using Nat.le_induction with
  | base => simp
  | succ L hkL ih =>
    rw [Finset.sum_Ico_succ_top hkL, ih,
      Finset.sum_comm (s := Finset.Ico (N L) (N (L + 1))) (t := Finset.Ico k L),
      ← Finset.sum_add_distrib, Finset.sum_Ico_succ_top hkL, Finset.Ico_self,
      Finset.sum_empty, add_zero]
    exact Finset.sum_congr rfl fun j hj =>
      Finset.sum_Ico_consecutive (f j) (hN (Finset.mem_Ico.mp hj).2) (hN (Nat.le_succ L))

theorem sum_Ico_block_chain_le (r : RecordFamily X H) (Ω : ℕ → History X)
    (N : ℕ → ℕ) (hN : Monotone N) {k : ℕ} {p : ℝ} (hp : (1 / 2 : ℝ) ^ k < p)
    (htail : ∀ j b : ℕ, N (j + 1) ≤ b →
      ∑ m ∈ Finset.Ico (N (j + 1)) b,
        r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (- (1 / 2 : ℝ) ^ j) ≤
          (1 / 8 : ℝ) ^ j)
    {L : ℕ} (hkL : k ≤ L) :
    (∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)),
      r.stepDefect (Ω l) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p)) ≤
      ∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j := by
  have hgeom : Summable fun j : ℕ => 2 * (1 / 4 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  set f : ℕ → ℕ → ℝ := fun j m =>
    (2 : ℝ) ^ (j - k + 1) * (r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (-p))
  have hchain : ∀ l ∈ Finset.Ico k L, ∀ m ∈ Finset.Ico (N l) (N (l + 1)),
      r.stepDefect (Ω l) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p) ≤
        ∑ j ∈ Finset.Ico k l, f j m := by
    intro l hl m _
    have hcb := mul_le_mul_of_nonneg_right (r.stepDefect_chain_bound Ω (Finset.mem_Ico.mp hl).1 m)
      (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) (-p))
    rw [Finset.sum_mul] at hcb
    exact le_trans hcb (le_of_eq (Finset.sum_congr rfl fun j _ => by dsimp [f]; ring))
  have hj_bound : ∀ j ∈ Finset.Ico k L,
      (∑ m ∈ Finset.Ico (N (j + 1)) (N L), f j m) ≤ 2 * (1 / 4 : ℝ) ^ j := by
    intro j hj
    have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
    have hjL : j + 1 ≤ L := (Finset.mem_Ico.mp hj).2
    have hpow_le : (1 / 2 : ℝ) ^ j ≤ p :=
      le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj) (le_of_lt hp)
    have hterm : ∀ m ∈ Finset.Ico (N (j + 1)) (N L),
        r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (-p) ≤
          r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (- (1 / 2 : ℝ) ^ j) :=
      fun m _ => mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg_of_le m hpow_le)
        (r.stepDefect_nonneg _ _ m)
    have hcoeff : (2 : ℝ) ^ (j - k + 1) ≤ 2 * (2 : ℝ) ^ j := by
      have hle : j - k + 1 ≤ j + 1 := by omega
      exact le_trans (pow_le_pow_right₀ (by norm_num) hle) (by rw [pow_succ'])
    calc
      ∑ m ∈ Finset.Ico (N (j + 1)) (N L), f j m
        = (2 : ℝ) ^ (j - k + 1) * ∑ m ∈ Finset.Ico (N (j + 1)) (N L),
            r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
          dsimp [f]; rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (j - k + 1) * ∑ m ∈ Finset.Ico (N (j + 1)) (N L),
            r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (- (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ j) * (1 / 8 : ℝ) ^ j :=
          mul_le_mul hcoeff (htail j (N L) (hN hjL))
            (Finset.sum_nonneg fun m _ => mul_nonneg (r.stepDefect_nonneg _ _ m)
              (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _)) (by positivity)
      _ = 2 * ((2 : ℝ) ^ j * (1 / 8 : ℝ) ^ j) := by ring
      _ = 2 * (1 / 4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  calc
    (∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)),
      r.stepDefect (Ω l) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p))
      ≤ ∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)),
          ∑ j ∈ Finset.Ico k l, f j m :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum (hchain l hl)
    _ = ∑ j ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N (j + 1)) (N L), f j m :=
        block_chain_double_sum_eq N hN f k L hkL
    _ ≤ ∑ j ∈ Finset.Ico k L, 2 * (1 / 4 : ℝ) ^ j := Finset.sum_le_sum hj_bound
    _ ≤ ∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j :=
        hgeom.sum_le_tsum (Finset.Ico k L) fun j _ => by positivity

lemma exists_lt_block (N : ℕ → ℕ) (hN : StrictMono N) (m : ℕ) :
    ∃ l : ℕ, m < N (l + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (hN.id_le (m + 1))⟩

/-- The block index $l$ such that $m \in [N_l, N_{l + 1})$ when $N_0 = 0 < N_1 < N_2 < \dots$. -/
noncomputable def blockIndex (N : ℕ → ℕ) (hN : StrictMono N) (m : ℕ) : ℕ :=
  have := Classical.decPred fun l : ℕ => m < N (l + 1)
  Nat.find (exists_lt_block N hN m)

private lemma blockIndex_eq_of_mem_Ico (N : ℕ → ℕ) (hN : StrictMono N) {l m : ℕ}
    (hm : m ∈ Finset.Ico (N l) (N (l + 1))) :
    blockIndex N hN m = l := by
  classical
  unfold blockIndex
  convert Nat.find_eq_iff (exists_lt_block N hN m) |>.mpr ⟨(Finset.mem_Ico.mp hm).2, ?_⟩
  intro j hj; push Not
  exact le_trans (hN.monotone (Nat.succ_le_of_lt hj)) (Finset.mem_Ico.mp hm).1

/-- The block-pasted history $\boldsymbol{\Omega}^*$ defined by $\Omega^*_m = \Omega^{(l)}_m$ for
$m \in [N_l, N_{l + 1})$. -/
noncomputable def pastedHistory (Ω : ℕ → History X) (N : ℕ → ℕ) (hN : StrictMono N) :
    History X := fun m => Ω (blockIndex N hN m) m

theorem pastedHistory_eq_on_block (Ω : ℕ → History X) (N : ℕ → ℕ) (hN : StrictMono N)
    {l m : ℕ} (hm : m ∈ Finset.Ico (N l) (N (l + 1))) :
    pastedHistory Ω N hN m = Ω l m := by
  unfold pastedHistory; rw [blockIndex_eq_of_mem_Ico N hN hm]

/-- Existence of strictly increasing geometric block boundaries with controlled weighted defect
tails. -/
theorem exists_geometric_tail_blocks (W : ℕ) (r : RecordFamily X H) (Ω : ℕ → History X)
    (hfast : ∀ k : ℕ, r.consistencyRate (Ω k) (Ω (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    ∃ N : ℕ → ℕ, N 0 = 0 ∧ StrictMono N ∧ (∀ k : ℕ, N k + (W + 1) ≤ N (k + 1)) ∧
      (∀ k : ℕ, W + 2 ^ (k + 1) ≤ N (k + 1)) ∧
      ∀ j b : ℕ, N (j + 1) ≤ b →
        ∑ m ∈ Finset.Ico (N (j + 1)) b,
          r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (- (1 / 2 : ℝ) ^ j) ≤
            (1 / 8 : ℝ) ^ j := by
  have hM : ∀ j : ℕ, ∃ M : ℕ, ∀ a b : ℕ, M ≤ a → a ≤ b →
      ∑ m ∈ Finset.Ico a b,
        r.stepDefect (Ω j) (Ω (j + 1)) m * ((m + 1 : ℕ) : ℝ) ^ (- (1 / 2 : ℝ) ^ j) ≤
          (1 / 8 : ℝ) ^ j := by
    intro j
    have hlt : r.consistencyRate (Ω j) (Ω (j + 1)) < (1 / 2 : ℝ) ^ j := by
      refine lt_of_le_of_lt (hfast j) ?_
      rw [pow_succ]; have : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
      linarith
    have hs := summable_weighted_of_gt_convergenceExponent
      (r.stepDefect_nonneg (Ω j) (Ω (j + 1))) ⟨1, r.stepDefect_le_one (Ω j) (Ω (j + 1))⟩ hlt
    exact sum_Ico_le_of_summable
      (fun m => mul_nonneg (r.stepDefect_nonneg _ _ m)
        (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _)) hs (by positivity)
  choose M hM_spec using hM
  let N : ℕ → ℕ := fun k =>
    Nat.rec 0 (fun j prev => max (prev + (W + 1)) (max (W + 2 ^ (j + 1)) (M j))) k
  have hN_step : ∀ k : ℕ,
      N (k + 1) = max (N k + (W + 1)) (max (W + 2 ^ (k + 1)) (M k)) := fun _ => rfl
  have hN_addW : ∀ k : ℕ, N k + (W + 1) ≤ N (k + 1) := fun k => by
    rw [hN_step k]; exact le_max_left _ _
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    have := hN_addW k; omega
  have hN_pow : ∀ k : ℕ, W + 2 ^ (k + 1) ≤ N (k + 1) := fun k => by
    rw [hN_step k]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_M : ∀ j : ℕ, M j ≤ N (j + 1) := fun j => by
    rw [hN_step j]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨N, rfl, hN_strict, hN_addW, hN_pow, fun j b hb => hM_spec j (N (j + 1)) b (hN_M j) hb⟩

/-- Fast-Cauchy block-pasting lemma for constructing the limit of a fast-Cauchy sequence. -/
theorem RecordFamily.exists_limit_of_fast_cauchy (r : RecordFamily X H) (Ω : ℕ → History X)
    (hfast : ∀ k : ℕ, r.consistencyRate (Ω k) (Ω (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    ∃ Ωstar : History X, ∀ k : ℕ, r.consistencyRate Ωstar (Ω k) ≤ (1 / 2 : ℝ) ^ k := by
  rcases exists_geometric_tail_blocks 1 r Ω hfast with ⟨N, _, hN_strict, _, _, htail⟩
  refine ⟨pastedHistory Ω N hN_strict, fun k => ?_⟩
  set Ωstar := pastedHistory Ω N hN_strict
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set p := (1 / 2 : ℝ) ^ k + ε
  have hp_gt : (1 / 2 : ℝ) ^ k < p := lt_add_of_pos_right _ hε
  refine convergenceExponent_le_of_summable (by positivity) ?_
  set g : ℕ → ℝ := fun m => r.stepDefect Ωstar (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p)
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m =>
    mul_nonneg (r.stepDefect_nonneg _ _ m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _)
  refine summable_of_sum_range_le hg_nonneg
    (c := (∑ m ∈ Finset.range (N k), g m) + ∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j) fun n => ?_
  set L := max k n
  have hkL : k ≤ L := le_max_left k n
  have hn_le_NL : n ≤ N L := le_trans (le_max_right k n) (hN_strict.id_le L)
  have hblock_eq : ∑ m ∈ Finset.Ico (N k) (N L), g m =
      ∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)),
        r.stepDefect (Ω l) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [sum_Ico_block_decomposition N hN_strict.monotone g k L hkL]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m hm => ?_
    dsimp [g, Ωstar]
    rw [r.stepDefect_def, r.stepFidelity_def, pastedHistory_eq_on_block Ω N hN_strict hm]; rfl
  calc
    ∑ m ∈ Finset.range n, g m
      ≤ ∑ m ∈ Finset.range (N L), g m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le_NL) fun m _ _ => hg_nonneg m
    _ = (∑ m ∈ Finset.range (N k), g m) + (∑ m ∈ Finset.Ico (N k) (N L), g m) :=
        (Finset.sum_range_add_sum_Ico g (hN_strict.monotone hkL)).symm
    _ ≤ (∑ m ∈ Finset.range (N k), g m) + ∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j := by
        rw [hblock_eq]
        linarith [sum_Ico_block_chain_le r Ω N hN_strict.monotone hp_gt htail hkL]

/-- General criterion deducing `CompleteSpace (Quotient s)` from existence of limits of fast-Cauchy
representative sequences. -/
theorem completeSpace_of_fast_cauchy {α : Type*} {s : Setoid α}
    [MetricSpace (Quotient s)] {d : α → α → ℝ}
    (hd : ∀ x y : α, dist (⟦x⟧ : Quotient s) ⟦y⟧ = d x y)
    (hfast_lim : ∀ Ω : ℕ → α, (∀ k : ℕ, d (Ω k) (Ω (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1)) →
      ∃ Ωstar : α, ∀ k : ℕ, d Ωstar (Ω k) ≤ (1 / 2 : ℝ) ^ k) :
    CompleteSpace (Quotient s) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun k => (1 / 2 : ℝ) ^ (k + 1)) (fun k => by positivity) fun u hu => ?_
  let Ω : ℕ → α := fun k => Quotient.out (u k)
  have hfast : ∀ k : ℕ, d (Ω k) (Ω (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hdist := hu k k (k + 1) le_rfl (Nat.le_succ k)
    have hmk : dist (u k) (u (k + 1)) = d (Ω k) (Ω (k + 1)) := by
      conv_lhs => rw [← Quotient.out_eq (u k), ← Quotient.out_eq (u (k + 1)), hd]
    linarith
  rcases hfast_lim Ω hfast with ⟨Ωstar, hΩstar⟩
  refine ⟨⟦Ωstar⟧, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hlim : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hk_bound : (1 / 2 : ℝ) ^ k < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)] using hK k hk
  have hdist_eq : dist (u k) (⟦Ωstar⟧ : Quotient s) = d Ωstar (Ω k) := by
    conv_lhs => rw [← Quotient.out_eq (u k), dist_comm, hd]
  rw [hdist_eq]; exact lt_of_le_of_lt (hΩstar k) hk_bound

/-- Completeness of the history space $(\widehat{\mathscr{H}}, \delta)$: holds for any
outcome set $X$ and any record family $r$ with no
topological assumptions on $X$ and no continuity assumptions on $r$. -/
instance HistoryQuotient.instCompleteSpace (r : RecordFamily X H) :
    CompleteSpace (HistoryQuotient r) :=
  completeSpace_of_fast_cauchy (fun _ _ => rfl) r.exists_limit_of_fast_cauchy

theorem historyQuotient_complete (r : RecordFamily X H) :
    CompleteSpace (HistoryQuotient r) := inferInstance

end Papers.arxiv_2609_37375
