module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.RegularizedMDP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Diagonal TD–PMD: Coordinate Weights, Algorithm, and Bellman Violation

Formalization of the coordinate-weighted relaxation assumption, Algorithm 1, and the
Bellman-violation decay lemma from Section 3 and Appendix A of
Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Main declarations

- Weights & fixed point: `IsDiagWeight`, `diagWeightMin`, `diagWeightMax`,
  `diagRelaxation_fixedPoint_iff`, `IsDiagWeight.diagRelaxation_fixedPoint_iff_fun`.
- Algorithm & coupled trajectory: `IsExactDiagTDPMD`, `exactDiagTDPMDSeq`,
  `isExactDiagTDPMD_exactDiagTDPMDSeq`, `IsExactDiagTDPMD.eq_of_isSimplexStrongConvex`.
- Bellman violation: `bellmanViolation`, `bellmanViolation_nonneg`, `bellmanViolation_succ_le`,
  `bellmanViolation_le_pow_mul`, `critic_sub_violation_le_regPolicyQValue`,
  `critic_sub_violation_le_regOptQValue`, `critic_sub_violation_le_next_regPolicyQValue`.

## Source correspondence

Corresponds to `exact-TD-PMD.tex` and `appendix.tex`:
, ,
, , and
.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Coordinate Weights, Fixed Points, and Exact Diagonal TD–PMD -/

section DiagWeightsAndAlgorithm
variable {S A : Type*}

/-- Diagonal coordinate-weight assumption $0 < w(s, a) \le 1$. -/
def IsDiagWeight (w : S × A → ℝ) : Prop := ∀ sa, 0 < w sa ∧ w sa ≤ 1

lemma isDiagWeight_def (w : S × A → ℝ) :
    IsDiagWeight w = ∀ sa, 0 < w sa ∧ w sa ≤ 1 := by unfold IsDiagWeight; rfl

@[simp, grind =] lemma isDiagWeight_iff {w : S × A → ℝ} :
    IsDiagWeight w ↔ ∀ sa, 0 < w sa ∧ w sa ≤ 1 := by unfold IsDiagWeight; rfl

lemma IsDiagWeight.pos {w : S × A → ℝ} (hw : IsDiagWeight w) (sa : S × A) : 0 < w sa :=
  (isDiagWeight_iff.mp hw sa).1

lemma IsDiagWeight.le_one {w : S × A → ℝ} (hw : IsDiagWeight w) (sa : S × A) : w sa ≤ 1 :=
  (isDiagWeight_iff.mp hw sa).2

lemma isDiagWeight_const_one : IsDiagWeight (fun _ : S × A ↦ (1 : ℝ)) :=
  isDiagWeight_iff.mpr fun _ ↦ ⟨zero_lt_one, le_rfl⟩

section WeightExtrema
variable [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Minimum coordinate weight $\underline{w} := \min_{s, a} w(s, a)$. -/
def diagWeightMin (w : S × A → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty w

lemma diagWeightMin_def (w : S × A → ℝ) :
    diagWeightMin w = Finset.univ.inf' Finset.univ_nonempty w := by unfold diagWeightMin; rfl

lemma diagWeightMin_le (w : S × A → ℝ) (sa : S × A) : diagWeightMin w ≤ w sa :=
  diagWeightMin_def w ▸ Finset.inf'_le w (Finset.mem_univ sa)

lemma IsDiagWeight.diagWeightMin_pos {w : S × A → ℝ} (hw : IsDiagWeight w) :
    0 < diagWeightMin w := by
  rw [diagWeightMin_def]; obtain ⟨sa, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  exact h ▸ hw.pos sa

lemma IsDiagWeight.diagWeightMin_le_one {w : S × A → ℝ} (hw : IsDiagWeight w) :
    diagWeightMin w ≤ 1 :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨a⟩ := ‹Nonempty A›; (diagWeightMin_le w (s, a)).trans (hw.le_one _)

@[simp] lemma diagWeightMin_const (c : ℝ) : diagWeightMin (fun _ : S × A ↦ c) = c :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨a⟩ := ‹Nonempty A›
  le_antisymm (diagWeightMin_le _ (s, a))
    (by rw [diagWeightMin_def]; exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)

/-- Maximum coordinate weight $\overline{w} := \max_{s, a} w(s, a)$. -/
def diagWeightMax (w : S × A → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty w

lemma diagWeightMax_def (w : S × A → ℝ) :
    diagWeightMax w = Finset.univ.sup' Finset.univ_nonempty w := by unfold diagWeightMax; rfl

lemma le_diagWeightMax (w : S × A → ℝ) (sa : S × A) : w sa ≤ diagWeightMax w :=
  diagWeightMax_def w ▸ Finset.le_sup' w (Finset.mem_univ sa)

lemma diagWeightMin_le_diagWeightMax (w : S × A → ℝ) : diagWeightMin w ≤ diagWeightMax w :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨a⟩ := ‹Nonempty A›
  (diagWeightMin_le w (s, a)).trans (le_diagWeightMax w (s, a))

lemma IsDiagWeight.diagWeightMax_pos {w : S × A → ℝ} (hw : IsDiagWeight w) :
    0 < diagWeightMax w := hw.diagWeightMin_pos.trans_le (diagWeightMin_le_diagWeightMax w)

lemma IsDiagWeight.diagWeightMax_le_one {w : S × A → ℝ} (hw : IsDiagWeight w) :
    diagWeightMax w ≤ 1 :=
  diagWeightMax_def w ▸ Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ hw.le_one sa

@[simp] lemma diagWeightMax_const (c : ℝ) : diagWeightMax (fun _ : S × A ↦ c) = c :=
  let ⟨s⟩ := ‹Nonempty S›; let ⟨a⟩ := ‹Nonempty A›
  le_antisymm (by rw [diagWeightMax_def]; exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦
    le_rfl) (le_diagWeightMax (fun _ : S × A ↦ c) (s, a))

end WeightExtrema

/-- Fixed-point invariance under coordinate-wise relaxation. -/
theorem diagRelaxation_fixedPoint_iff [Fintype S] [Fintype A] (P : S → A → PMF S)
    (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (π : S → PMF A) (Q : S × A → ℝ)
    {w : S × A → ℝ} {sa : S × A} (hw : w sa ≠ 0) :
    Q sa = Q sa + w sa * (regQBellmanOp P r h τ γ π Q sa - Q sa) ↔
      regQBellmanOp P r h τ γ π Q sa = Q sa :=
  ⟨fun hf ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : w sa * _ = 0)).resolve_left hw),
    fun hf ↦ by rw [hf, sub_self, mul_zero, add_zero]⟩

theorem IsDiagWeight.diagRelaxation_fixedPoint_iff_fun [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal) (τ γ : ℝ) (π : S → PMF A)
    (Q : S × A → ℝ) {w : S × A → ℝ} (hw : IsDiagWeight w) :
    (∀ sa, Q sa = Q sa + w sa * (regQBellmanOp P r h τ γ π Q sa - Q sa)) ↔
      regQBellmanOp P r h τ γ π Q = Q :=
  (forall_congr' fun sa ↦ diagRelaxation_fixedPoint_iff P r h τ γ π Q (hw.pos sa).ne').trans
    funext_iff.symm

/-- Exact diagonal TD–PMD trajectory predicate, supporting
variable policy stepsizes $\eta_k$. -/
def IsExactDiagTDPMD [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ γ : ℝ) (ηSeq : ℕ → ℝ) (w : S × A → ℝ)
    (QSeq : ℕ → S × A → ℝ) (πSeq : ℕ → S → PMF A) : Prop :=
  (∀ k s, IsPMDStep h (QSeq k) τ (ηSeq k) (πSeq k) (πSeq (k + 1)) s) ∧
    (∀ k sa, QSeq (k + 1) sa =
      QSeq k sa + w sa * (regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq k) sa - QSeq k sa))

lemma isExactDiagTDPMD_def [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ γ : ℝ) (ηSeq : ℕ → ℝ) (w : S × A → ℝ) (QSeq : ℕ → S × A → ℝ)
    (πSeq : ℕ → S → PMF A) : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq =
      ((∀ k s, IsPMDStep h (QSeq k) τ (ηSeq k) (πSeq k) (πSeq (k + 1)) s) ∧ (∀ k sa, QSeq (k + 1) sa
        = QSeq k sa + w sa * (regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq k) sa - QSeq k sa))) :=
  by unfold IsExactDiagTDPMD; rfl

@[simp, grind =] lemma isExactDiagTDPMD_iff [Fintype S] [Fintype A] {P : S → A → PMF S}
    {r : S → A → ℝ} {h : (A → ℝ) → EReal} {τ γ : ℝ} {ηSeq : ℕ → ℝ} {w : S × A → ℝ}
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} :
    IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq ↔
      (∀ k s, IsPMDStep h (QSeq k) τ (ηSeq k) (πSeq k) (πSeq (k + 1)) s) ∧ (∀ k sa, QSeq (k + 1) sa
        = QSeq k sa + w sa * (regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq k) sa - QSeq k sa)) :=
  by unfold IsExactDiagTDPMD; rfl

lemma IsExactDiagTDPMD.pmdStep [Fintype S] [Fintype A] {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} {τ γ : ℝ} {ηSeq : ℕ → ℝ} {w : S × A → ℝ} {QSeq : ℕ → S × A → ℝ}
    {πSeq : ℕ → S → PMF A} (halg : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq)
    (k : ℕ) (s : S) : IsPMDStep h (QSeq k) τ (ηSeq k) (πSeq k) (πSeq (k + 1)) s :=
  (isExactDiagTDPMD_iff.mp halg).1 k s

lemma IsExactDiagTDPMD.critic_update [Fintype S] [Fintype A] {P : S → A → PMF S} {r : S → A → ℝ}
    {h : (A → ℝ) → EReal} {τ γ : ℝ} {ηSeq : ℕ → ℝ} {w : S × A → ℝ} {QSeq : ℕ → S × A → ℝ}
    {πSeq : ℕ → S → PMF A} (halg : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq) (k : ℕ)
    (sa : S × A) : QSeq (k + 1) sa = QSeq k sa + w sa *
      (regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq k) sa - QSeq k sa) :=
  (isExactDiagTDPMD_iff.mp halg).2 k sa

theorem IsExactDiagTDPMD.isPolicyInteriorDom [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ : ℝ} (hτ : 0 ≤ τ) {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) {w : S × A → ℝ}
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq) : ∀ k, IsPolicyInteriorDom h (πSeq k)
  | 0 => hInit
  | k + 1 => IsPMDStep.isPolicyInteriorDom hh hτ (hη k)
      (halg.isPolicyInteriorDom hh hτ hη hInit k) (halg.pmdStep k)

/-- Canonical coupled sequence constructor for exact diagonal TD–PMD. -/
def exactDiagTDPMDSeq [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) (w : S × A → ℝ) (Q₀ : S × A → ℝ)
    (π₀ : S → PMF A) : ℕ → (S × A → ℝ) × (S → PMF A)
  | 0 => (Q₀, π₀)
  | k + 1 =>
    let cur := exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k
    let πNext := pmdNextPolicy hh cur.1 hτ (hη k) cur.2
    (fun sa ↦ cur.1 sa + w sa * (regQBellmanOp P r h τ γ πNext cur.1 sa - cur.1 sa), πNext)

@[simp] lemma exactDiagTDPMDSeq_zero [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) (w : S × A → ℝ) (Q₀ : S × A → ℝ) (π₀ : S → PMF A) :
    exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ 0 = (Q₀, π₀) := by rw [exactDiagTDPMDSeq]

@[simp] lemma exactDiagTDPMDSeq_succ_snd [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) (w : S × A → ℝ) (Q₀ : S × A → ℝ) (π₀ : S → PMF A)
    (k : ℕ) : (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ (k + 1)).2 =
      pmdNextPolicy hh (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).1 hτ (hη k)
        (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).2 := by rw [exactDiagTDPMDSeq]

@[simp] lemma exactDiagTDPMDSeq_succ_fst [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) (w : S × A → ℝ) (Q₀ : S × A → ℝ) (π₀ : S → PMF A)
    (k : ℕ) (sa : S × A) : (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ (k + 1)).1 sa =
      (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).1 sa + w sa *
        (regQBellmanOp P r h τ γ (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ (k + 1)).2
          (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).1 sa -
          (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).1 sa) := by rw [exactDiagTDPMDSeq]

/-- The canonical sequence `exactDiagTDPMDSeq` satisfies `IsExactDiagTDPMD`. -/
theorem isExactDiagTDPMD_exactDiagTDPMDSeq [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ) {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) (w : S × A → ℝ)
    (Q₀ : S × A → ℝ) (π₀ : S → PMF A) :
    IsExactDiagTDPMD P r h τ γ ηSeq w
      (fun k ↦ (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).1)
      (fun k ↦ (exactDiagTDPMDSeq P r hh hτ γ hη w Q₀ π₀ k).2) := by
  rw [isExactDiagTDPMD_iff]; exact ⟨fun k s ↦ by
    rw [exactDiagTDPMDSeq_succ_snd]; exact isPMDStep_pmdNextPolicy hh _ hτ (hη k) _ s,
    fun k sa ↦ exactDiagTDPMDSeq_succ_fst ..⟩

/-- Under strong convexity of $h$, any two exact diagonal TD–PMD trajectories sharing the same
initialization coincide at every iteration. -/
theorem IsExactDiagTDPMD.eq_of_isSimplexStrongConvex [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {lam : ℝ} (hsc : IsSimplexStrongConvex h lam) {τ : ℝ} (hτ : 0 ≤ τ) (γ : ℝ)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) {w : S × A → ℝ}
    {QSeq₁ QSeq₂ : ℕ → S × A → ℝ} {πSeq₁ πSeq₂ : ℕ → S → PMF A}
    (halg₁ : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq₁ πSeq₁)
    (halg₂ : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq₂ πSeq₂) (hQ₀ : QSeq₁ 0 = QSeq₂ 0)
    (hπ₀ : πSeq₁ 0 = πSeq₂ 0) (hInit : IsPolicyInteriorDom h (πSeq₁ 0)) :
    ∀ k, QSeq₁ k = QSeq₂ k ∧ πSeq₁ k = πSeq₂ k
  | 0 => ⟨hQ₀, hπ₀⟩
  | k + 1 => by
    have ih := halg₁.eq_of_isSimplexStrongConvex hh hsc hτ γ hη halg₂ hQ₀ hπ₀ hInit k
    have hCur := halg₁.isPolicyInteriorDom hh hτ hη hInit k
    have hπ : πSeq₁ (k + 1) = πSeq₂ (k + 1) := by
      ext s : 1
      have hs₂ : IsPMDStep h (QSeq₁ k) τ (ηSeq k) (πSeq₁ k) (πSeq₂ (k + 1)) s := by
        simpa only [ih.1, ih.2] using halg₂.pmdStep k s
      exact (halg₁.pmdStep k s).eq_of_isSimplexStrongConvex hs₂ hh hsc hτ (hη k) hCur
    exact ⟨funext fun sa ↦ by rw [halg₁.critic_update k sa, halg₂.critic_update k sa, ih.1, hπ],
      hπ⟩

end DiagWeightsAndAlgorithm

/-! ### 2. Bellman Violation and Critic Comparisons -/

section BellmanViolation
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Bellman violation $\delta_k :=
\frac{\|W [Q - \mathcal{F}_\tau^\pi Q]_+\|_\infty}{\underline{w}(1 - \gamma)}$. -/
def bellmanViolation (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ γ : ℝ) (w : S × A → ℝ) (Q : S × A → ℝ) (π : S → PMF A) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
    w sa * max (Q sa - regQBellmanOp P r h τ γ π Q sa) 0) / (diagWeightMin w * (1 - γ))

lemma bellmanViolation_def (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ γ : ℝ) (w : S × A → ℝ) (Q : S × A → ℝ) (π : S → PMF A) :
    bellmanViolation P r h τ γ w Q π = (Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
      w sa * max (Q sa - regQBellmanOp P r h τ γ π Q sa) 0) / (diagWeightMin w * (1 - γ)) := by
  unfold bellmanViolation; rfl

theorem bellmanViolation_nonneg (P : S → A → PMF S) (r : S → A → ℝ) (h : (A → ℝ) → EReal)
    (τ : ℝ) {γ : ℝ} (hγ₁ : γ < 1) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (Q : S × A → ℝ) (π : S → PMF A) : 0 ≤ bellmanViolation P r h τ γ w Q π := by
  rw [bellmanViolation_def]; obtain ⟨s⟩ := ‹Nonempty S›; obtain ⟨a⟩ := ‹Nonempty A›
  exact div_nonneg ((mul_nonneg (hw.pos (s, a)).le (le_max_right _ _)).trans
    (Finset.le_sup' (fun x : S × A ↦ w x * max (Q x - regQBellmanOp P r h τ γ π Q x) 0)
      (Finset.mem_univ (s, a)))) (mul_pos hw.diagWeightMin_pos (sub_pos.mpr hγ₁)).le

omit [Nonempty S] [Nonempty A] in
private lemma regQBellmanOp_le_of_isPMDStep (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (τ : ℝ) {γ η : ℝ} (hγ₀ : 0 ≤ γ)
    (hη : 0 < η) {Q : S × A → ℝ} {πCur πNext : S → PMF A} (hCur : IsPolicyInteriorDom h πCur)
    (hstep : ∀ s, IsPMDStep h Q τ η πCur πNext s) :
    regQBellmanOp P r h τ γ πCur Q ≤ regQBellmanOp P r h τ γ πNext Q := by
  intro sa; simp only [regQBellmanOp_apply]
  refine bellmanActionVal_mono P r hγ₀ (fun s' ↦ ?_) sa.1 sa.2
  have hmax : (∑ a : A, (πCur s' a).toReal * Q (s', a)) - τ * regPolicyVal h πCur s' -
      η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) (πCur s').toProbDist (πCur s').toProbDist ≤
      (∑ a : A, (πNext s' a).toReal * Q (s', a)) - τ * regPolicyVal h πNext s' - η⁻¹ *
        bregmanDivergence (fun z ↦ (h z).toReal) (πNext s').toProbDist (πCur s').toProbDist := by
    simpa only [regPolicyVal_apply, PMF.toProbDist_apply] using
      isMaxOn_iff.mp (isPMDStep_iff_isMaxOn.mp (hstep s')) _ (πCur s').isProbDist_toProbDist
  have hDnn := bregmanStateDiv_nonneg hh hCur πNext s'
  rw [bregmanStateDiv_apply] at hDnn; rw [bregmanDivergence_self, mul_zero, sub_zero] at hmax
  linarith [mul_nonneg (inv_nonneg.mpr hη.le) hDnn]

omit [Nonempty S] [Nonempty A] in
private lemma regQBellmanOp_sub_regQBellmanOp (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ γ : ℝ) (π : S → PMF A) (Q₁ Q₂ : S × A → ℝ) (sa : S × A) :
    regQBellmanOp P r h τ γ π Q₁ sa - regQBellmanOp P r h τ γ π Q₂ sa =
      γ * saTransitionOp P π (Q₁ - Q₂) sa := by
  rw [regQBellmanOp_eq_saTransitionOp, regQBellmanOp_eq_saTransitionOp, map_sub, Pi.sub_apply]; ring

/-- Linear decay of the Bellman violation. -/
theorem bellmanViolation_succ_le (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) {w : S × A → ℝ} (hw : IsDiagWeight w)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq) (hτ : 0 ≤ τ) (k : ℕ) :
    bellmanViolation P r h τ γ w (QSeq (k + 1)) (πSeq (k + 1)) ≤
      (1 - diagWeightMin w * (1 - γ)) * bellmanViolation P r h τ γ w (QSeq k) (πSeq k) := by
  have hCur := halg.isPolicyInteriorDom hh hτ hη hInit k
  have hact := regQBellmanOp_le_of_isPMDStep P r hh τ hγ₀ (hη k) hCur (halg.pmdStep k)
  let R sa := regQBellmanOp P r h τ γ (πSeq k) (QSeq k) sa - QSeq k sa
  let Rhat sa := regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq k) sa - QSeq k sa
  let Rnext sa := regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq (k + 1)) sa - QSeq (k + 1) sa
  let T := saTransitionOp P (πSeq (k + 1))
  have hR_le sa : R sa ≤ Rhat sa := sub_le_sub_right (hact sa) _
  have hdiffQ : QSeq (k + 1) - QSeq k = fun sa ↦ w sa * Rhat sa := by
    ext sa; rw [Pi.sub_apply, halg.critic_update k sa]; ring
  have hRnext_ge sa : (1 - w sa) * R sa + γ * T (fun x ↦ w x * R x) sa ≤ Rnext sa := by
    have hdiff := regQBellmanOp_sub_regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq (k + 1)) (QSeq k)
      sa
    rw [hdiffQ] at hdiff
    have hRnext_eq : Rnext sa = (1 - w sa) * Rhat sa + γ * T (fun x ↦ w x * Rhat x) sa := by
      dsimp only [Rnext, Rhat, T]; linarith [halg.critic_update k sa]
    rw [hRnext_eq]; exact add_le_add (mul_le_mul_of_nonneg_left (hR_le sa)
      (sub_nonneg.mpr (hw.le_one sa))) (mul_le_mul_of_nonneg_left (saTransitionOp_mono P _
        (fun x ↦ mul_le_mul_of_nonneg_left (hR_le x) (hw.pos x).le) sa) hγ₀)
  let F sa := w sa * max (-R sa) 0; let M : ℝ := Finset.univ.sup' Finset.univ_nonempty F
  have hM_ge sa : F sa ≤ M := Finset.le_sup' F (Finset.mem_univ sa)
  have hM_nn : 0 ≤ M := let ⟨s⟩ := ‹Nonempty S›; let ⟨a⟩ := ‹Nonempty A›
    (mul_nonneg (hw.pos (s, a)).le (le_max_right _ _)).trans (hM_ge (s, a))
  have hpos_part sa : w sa * max (-Rnext sa) 0 ≤ (1 - diagWeightMin w * (1 - γ)) * M := by
    have hneg : -T (fun x ↦ w x * R x) sa = T (fun x ↦ w x * (-R x)) sa := by
      rw [← Pi.neg_apply, ← map_neg]; exact congrArg (T · sa) (funext fun x ↦ by simp [mul_neg])
    have hsum_le : -T (fun x ↦ w x * R x) sa ≤ T F sa := hneg ▸ saTransitionOp_mono P _
      (fun x ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hw.pos x).le) sa
    have h0 : (0 : S × A → ℝ) ≤ F := fun x ↦ mul_nonneg (hw.pos x).le (le_max_right _ _)
    have hT_nn : 0 ≤ T F sa := by
      simpa only [map_zero, Pi.zero_apply] using saTransitionOp_mono P (πSeq (k + 1)) h0 sa
    have hmax_le : max (-Rnext sa) 0 ≤ (1 - w sa) * max (-R sa) 0 + γ * T F sa := max_le (by
      linarith [neg_le_neg (hRnext_ge sa), mul_le_mul_of_nonneg_left (le_max_left (-R sa) 0)
        (sub_nonneg.mpr (hw.le_one sa)), mul_le_mul_of_nonneg_left hsum_le hγ₀])
      (add_nonneg (mul_nonneg (sub_nonneg.mpr (hw.le_one sa)) (le_max_right _ _))
        (mul_nonneg hγ₀ hT_nn))
    have hsum_M : T F sa ≤ M :=
      (saTransitionOp_mono P _ hM_ge sa).trans_eq (congrFun (saTransitionOp_const P _ M) sa)
    linarith [mul_le_mul_of_nonneg_left hmax_le (hw.pos sa).le,
      mul_le_mul_of_nonneg_left (hM_ge sa) (sub_nonneg.mpr (hw.le_one sa)),
      mul_le_mul_of_nonneg_left hsum_M (mul_nonneg hγ₀ (hw.pos sa).le),
      mul_le_mul_of_nonneg_right (by nlinarith [diagWeightMin_le w sa, sub_pos.mpr hγ₁] :
        1 - w sa * (1 - γ) ≤ 1 - diagWeightMin w * (1 - γ)) hM_nn]
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
      w sa * max (QSeq (k + 1) sa - regQBellmanOp P r h τ γ (πSeq (k + 1)) (QSeq (k + 1)) sa) 0) ≤
      (1 - diagWeightMin w * (1 - γ)) * M := Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ by
    simpa only [Rnext, neg_sub] using hpos_part sa
  have hM_eq : M = Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
      w sa * max (QSeq k sa - regQBellmanOp P r h τ γ (πSeq k) (QSeq k) sa) 0 :=
    congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun sa ↦ by simp only [F, R, neg_sub])
  rw [bellmanViolation_def, bellmanViolation_def, ← hM_eq, mul_div_assoc']
  exact (div_le_div_iff_of_pos_right (mul_pos hw.diagWeightMin_pos (sub_pos.mpr hγ₁))).mpr hsup_le

theorem bellmanViolation_le_pow_mul (P : S → A → PMF S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ηSeq : ℕ → ℝ} (hη : ∀ k, 0 < ηSeq k) {w : S × A → ℝ} (hw : IsDiagWeight w)
    {QSeq : ℕ → S × A → ℝ} {πSeq : ℕ → S → PMF A} (hInit : IsPolicyInteriorDom h (πSeq 0))
    (halg : IsExactDiagTDPMD P r h τ γ ηSeq w QSeq πSeq) (hτ : 0 ≤ τ) (k : ℕ) :
    bellmanViolation P r h τ γ w (QSeq k) (πSeq k) ≤
      (1 - diagWeightMin w * (1 - γ)) ^ k * bellmanViolation P r h τ γ w (QSeq 0) (πSeq 0) := by
  have hfac_nn : 0 ≤ 1 - diagWeightMin w * (1 - γ) := by
    nlinarith [hw.diagWeightMin_le_one, sub_pos.mpr hγ₁]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]; exact (bellmanViolation_succ_le P r hh τ hγ₀ hγ₁ hη hw hInit halg
      hτ k).trans (mul_le_mul_of_nonneg_left ih hfac_nn)

private lemma sub_bellmanViolation_le_regQBellmanOp (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ : ℝ) {γ : ℝ} (hγ₁ : γ < 1) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (Q : S × A → ℝ) (π : S → PMF A) :
    Q - Function.const (S × A) (bellmanViolation P r h τ γ w Q π) ≤
      regQBellmanOp P r h τ γ π (Q - Function.const (S × A) (bellmanViolation P r h τ γ w Q π)) :=
  fun sa ↦ by
  let δ := bellmanViolation P r h τ γ w Q π
  have hden := mul_pos hw.diagWeightMin_pos (sub_pos.mpr hγ₁)
  have hsup : w sa * max (Q sa - regQBellmanOp P r h τ γ π Q sa) 0 ≤
      diagWeightMin w * (1 - γ) * δ :=
    (Finset.le_sup' (fun x : S × A ↦ w x * max (Q x - regQBellmanOp P r h τ γ π Q x) 0)
      (Finset.mem_univ sa)).trans_eq (mul_div_cancel₀ _ hden.ne').symm
  have hmin_le := mul_le_mul_of_nonneg_right (diagWeightMin_le w sa)
    (mul_nonneg (sub_pos.mpr hγ₁).le (bellmanViolation_nonneg P r h τ hγ₁ hw Q π))
  have hmax : Q sa - regQBellmanOp P r h τ γ π Q sa ≤ (1 - γ) * δ := (le_max_left _ 0).trans
    (((le_div_iff₀' (hw.pos sa)).mpr hsup).trans ((div_le_iff₀ (hw.pos sa)).mpr (by linarith)))
  rw [Pi.sub_apply, Function.const_apply, show Q - Function.const (S × A) δ =
      Q + Function.const (S × A) (-δ) by ext x; simp [sub_eq_add_neg],
    regQBellmanOp_add_const, Pi.add_apply, Function.const_apply]; linarith

/-- Critic comparison with current policy Q-value:
$Q - \delta \mathbf{1} \le Q_\tau^\pi$. -/
theorem critic_sub_violation_le_regPolicyQValue (P : S → A → PMF S) (r : S → A → ℝ)
    (h : (A → ℝ) → EReal) (τ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {w : S × A → ℝ} (hw : IsDiagWeight w) (Q : S × A → ℝ) (π : S → PMF A) (sa : S × A) :
    Q sa - bellmanViolation P r h τ γ w Q π ≤ regPolicyQValue P r h τ hγ₀ hγ₁ π sa :=
  le_regPolicyQValue_of_le_regQBellmanOp P r h τ hγ₀ hγ₁ π
    (sub_bellmanViolation_le_regQBellmanOp P r h τ hγ₁ hw Q π) sa

/-- Critic comparison with optimal Q-value:
$Q - \delta \mathbf{1} \le Q_\tau^*$. -/
theorem critic_sub_violation_le_regOptQValue (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : S × A → ℝ} (hw : IsDiagWeight w)
    (Q : S × A → ℝ) (π : S → PMF A) (sa : S × A) :
    Q sa - bellmanViolation P r h τ γ w Q π ≤ regOptQValue P r hh hτ hγ₀ hγ₁ sa :=
  (critic_sub_violation_le_regPolicyQValue P r h τ hγ₀ hγ₁ hw Q π sa).trans
    (regPolicyQValue_le_regOptQValue P r hh hτ hγ₀ hγ₁ π sa)

/-- Critic comparison with next-iterate policy Q-value:
$Q_k - \delta_k \mathbf{1} \le Q_\tau^{\pi_{k+1}}$. -/
theorem critic_sub_violation_le_next_regPolicyQValue (P : S → A → PMF S) (r : S → A → ℝ)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (τ : ℝ) {γ η : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hη : 0 < η) {w : S × A → ℝ} (hw : IsDiagWeight w)
    {Q : S × A → ℝ} {πCur πNext : S → PMF A} (hCur : IsPolicyInteriorDom h πCur)
    (hstep : ∀ s, IsPMDStep h Q τ η πCur πNext s) (sa : S × A) :
    Q sa - bellmanViolation P r h τ γ w Q πCur ≤ regPolicyQValue P r h τ hγ₀ hγ₁ πNext sa := by
  let δ := bellmanViolation P r h τ γ w Q πCur
  have hsh π x : regQBellmanOp P r h τ γ π (Q - Function.const (S × A) δ) x =
      regQBellmanOp P r h τ γ π Q x - γ * δ := by
    rw [show Q - Function.const (S × A) δ = Q + Function.const (S × A) (-δ) by
      ext y; simp [sub_eq_add_neg], regQBellmanOp_add_const, Pi.add_apply, Function.const_apply]
    ring
  have hle : Q - Function.const (S × A) δ ≤
      regQBellmanOp P r h τ γ πNext (Q - Function.const (S × A) δ) := fun x ↦ by
    have h1 := sub_bellmanViolation_le_regQBellmanOp P r h τ hγ₁ hw Q πCur x
    have h2 := regQBellmanOp_le_of_isPMDStep P r hh τ hγ₀ hη hCur hstep x
    rw [Pi.sub_apply, Function.const_apply] at h1 ⊢; linarith [hsh πCur x, hsh πNext x]
  exact le_regPolicyQValue_of_le_regQBellmanOp P r h τ hγ₀ hγ₁ πNext hle sa

end BellmanViolation

end Papers.arxiv_2609_39837

end
end
