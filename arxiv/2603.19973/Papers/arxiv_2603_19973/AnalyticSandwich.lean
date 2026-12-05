module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico,
   "Borel selection of dominating hyperplanes", arXiv:2603.19973 (v2),
   https://arxiv.org/abs/2603.19973. Original paper copyright (c) 2026
   Eugenio Clerico, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.Basic
import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.NovikovSeparation

/-!
# Analytic Sandwich Lemma and Borel Majoration

This module formalizes Sections 2 and 3 of Eugenio Clerico, *Borel selection of dominating
hyperplanes* (`arXiv:2603.19973v2`), under standard Lean axioms over
`PaperLib.MeasureTheory.Semianalytic`.

Given a standard Borel space $X$, an upper semi-analytic function $u$ on $X$, and a lower
semi-analytic function $l$ on $X$ satisfying $u(x) \le l(x)$ for every $x \in X$, Lusin's Borel
separation theorem applied across rational thresholds produces a Borel measurable interpolator $f$
satisfying $u(x) \le f(x) \le l(x)$ pointwise on $X$, both for extended-real values in
$[-\infty, \infty]$ and for finite real values in $\mathbb{R}$. Specializing the sandwich theorem to
$u = l = f$ recovers Souslin's function-measurability criterion that any simultaneously upper and
lower semi-analytic function is Borel measurable.

Complementarily, Novikov's countable coanalytic covering theorem yields a finite real-valued Borel
majorant $f : X \to \mathbb{R}$ for every upper semi-analytic function $u : X \to [-\infty, \infty]$
satisfying $u(x) \ne \infty$ everywhere (and in particular for every $u : X \to \mathbb{R}$),
together with symmetric Borel minorants for lower semi-analytic functions never equal to $-\infty$.
Combining the extended-real Borel sandwich with Novikov Borel majorants and minorants yields a
finite real-valued Borel interpolator $f : X \to \mathbb{R}$ whenever $u : X \to [-\infty, \infty]$
is upper semi-analytic with $u(x) \ne \infty$, $l : X \to [-\infty, \infty]$ is lower semi-analytic
with $l(x) \ne -\infty$, and $u \le l$ pointwise.

## Main declarations

- Extended-real analytic sandwich producing a Borel measurable $f : X \to [-\infty, \infty]$ with
  $u \le f \le l$ pointwise:
  `exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic`
  (in `Papers.arxiv_2603_19973`).
- Indicator-function specialization producing a measurable set $B \subseteq X$ with
  $\mathbf{1}_A \le \mathbf{1}_B \le \mathbf{1}_C$ pointwise:
  `Papers.arxiv_2603_19973.exists_measurableSet_indicator_between`.
- Real-valued analytic sandwich producing a Borel measurable $f : X \to \mathbb{R}$ with
  $u \le f \le l$ pointwise:
  `Papers.arxiv_2603_19973.exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic`.
- Souslin's function-measurability criterion deduced directly by specializing the analytic sandwich
  theorem to $u = l = f$:
  `Papers.arxiv_2603_19973.measurable_of_upperSemianalytic_of_lowerSemianalytic_sandwich`,
  `Papers.arxiv_2603_19973.measurable_ereal_of_upperSemianalytic_of_lowerSemianalytic_sandwich`.
- Novikov Borel majorant theorem for extended-real upper semi-analytic functions avoiding $+\infty$
  and for real-valued upper semi-analytic functions:
  `Papers.arxiv_2603_19973.exists_measurable_real_ge_of_upperSemianalytic_ne_top`,
  `Papers.arxiv_2603_19973.exists_measurable_ge_of_upperSemianalytic`.
- Symmetric Novikov Borel minorant theorems for lower semi-analytic functions:
  `Papers.arxiv_2603_19973.exists_measurable_real_le_of_lowerSemianalytic_ne_bot`,
  `Papers.arxiv_2603_19973.exists_measurable_le_of_lowerSemianalytic`.
- Extended finite-interpolator analytic sandwich producing a real-valued Borel function
  $f : X \to \mathbb{R}$ between $u : X \to [-\infty, \infty)$ and $l : X \to (-\infty, \infty]$:
`Papers.arxiv_2603_19973.exists_measurable_real_between_of_upperSemianalytic_of_lowerSemianalytic`
- Concrete non-vacuity witnesses on $\mathbb{R}$:
  `Papers.arxiv_2603_19973.exists_measurable_ereal_between_Icc_bot_top`,
  `Papers.arxiv_2603_19973.exists_measurable_between_neg_sq_sub_one_and_sq_add_one`,
  `Papers.arxiv_2603_19973.exists_measurable_between_Icc_indicator_real`,
  `Papers.arxiv_2603_19973.exists_measurable_ge_sq_real`,
  `Papers.arxiv_2603_19973.exists_measurable_real_between_Icc_bot_top`.

## Source correspondence

Source file: `papero.tex` (`arXiv:2603.19973v2`)

- Section 2 (`Preliminaries`, lines 76–86): standard Borel spaces, analytic
  ($\boldsymbol{\Sigma}^1_1$) and coanalytic ($\boldsymbol{\Pi}^1_1$) sets, Lusin separation,
  Souslin's theorem, upper and lower semi-analytic functions, and stability under optimization over
  analytic domains (provided by `PaperLib.MeasureTheory.Semianalytic`).
- Section 3 (`Analytic sandwich lemma`, lines 88–119) and Section 1 restatement
  (`\begin{reflem}{lemma:sandwich}`, lines 70–72):
  - Extended-real sandwich remark (`[-\infty, \infty]`, line 106):
    `exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic`
    (in `Papers.arxiv_2603_19973`).
  - Indicator-function Lusin base case (line 98): see
    `Papers.arxiv_2603_19973.exists_measurableSet_indicator_between`.
  - Analytic sandwich lemma (`\label{lemma:sandwich}`, lines 93–95;
    `\begin{reflem}{lemma:sandwich}`, lines 70–72): see
    `Papers.arxiv_2603_19973.exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic`.
  - Souslin function-measurability specialization remark (`u = l = f`, line 90): see
    `Papers.arxiv_2603_19973.measurable_of_upperSemianalytic_of_lowerSemianalytic_sandwich` and
    `Papers.arxiv_2603_19973.measurable_ereal_of_upperSemianalytic_of_lowerSemianalytic_sandwich`.
  - Novikov Borel majorant lemma (`\label{lemma:novikov}`, lines 109–115) and symmetric minorants:
    `Papers.arxiv_2603_19973.exists_measurable_real_ge_of_upperSemianalytic_ne_top`,
    `Papers.arxiv_2603_19973.exists_measurable_ge_of_upperSemianalytic`,
    `Papers.arxiv_2603_19973.exists_measurable_real_le_of_lowerSemianalytic_ne_bot`,
    `Papers.arxiv_2603_19973.exists_measurable_le_of_lowerSemianalytic`.
  - Extended finite-interpolator sandwich remark (`u : X → [-\infty, \infty)` and
    `l : X → (-\infty, \infty]`, line 117): see
`Papers.arxiv_2603_19973.exists_measurable_real_between_of_upperSemianalytic_of_lowerSemianalytic`
-/

public section

namespace Papers.arxiv_2603_19973

open MeasureTheory PaperLib.MeasureTheory

section AnalyticSandwich

/-- **Extended-real analytic sandwich**: if $X$ is a standard Borel space, $u : X \to [-\infty,
\infty]$ is upper semi-analytic, $l : X \to [-\infty, \infty]$ is lower semi-analytic, and
$u(x) \le l(x)$ for every $x \in X$, then there exists a Borel measurable function
$f : X \to [-\infty, \infty]$ such that $u(x) \le f(x) \le l(x)$ for every $x \in X$. -/
theorem exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {u l : X → EReal}
    (hu : UpperSemianalytic u) (hl : LowerSemianalytic l) (hle : ∀ x : X, u x ≤ l x) :
    ∃ f : X → EReal, Measurable f ∧ (∀ x : X, u x ≤ f x) ∧ ∀ x : X, f x ≤ l x := by
  have hsep : ∀ q : ℚ, ∃ B : Set X, MeasurableSet B ∧
      {x : X | ((q : ℝ) : EReal) < u x} ⊆ B ∧ B ⊆ {x : X | ((q : ℝ) : EReal) ≤ l x} :=
    fun q ↦ (upperSemianalytic_iff.mp hu
      ((q : ℝ) : EReal)).exists_measurableSet_subset_of_isBorelCoanalytic
      (hl.isBorelCoanalytic_ge ((q : ℝ) : EReal))
      fun x hx ↦ hx.le.trans (hle x)
  choose B hB_meas huB hBl using hsep
  classical
  let f : X → EReal := fun x ↦ ⨆ q : ℚ, if x ∈ B q then ((q : ℝ) : EReal) else ⊥
  have hf_meas : Measurable f :=
    Measurable.iSup fun q : ℚ ↦ Measurable.ite (hB_meas q) measurable_const measurable_const
  refine ⟨f, hf_meas, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_contra hnot
    obtain ⟨q, hfq, hqu⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hnot)
    have hxB : x ∈ B q := huB q hqu
    have hqf : ((q : ℝ) : EReal) ≤ f x := by
      refine le_iSup_of_le q ?_
      simp [hxB]
    exact hfq.not_ge hqf
  · refine iSup_le fun q : ℚ ↦ ?_
    split_ifs with hxB
    · exact hBl q hxB
    · exact bot_le

/-- **Indicator analytic sandwich**: if $X$ is a standard Borel space and the real indicator
functions $\mathbf{1}_A, \mathbf{1}_C : X \to \mathbb{R}$ are respectively upper semi-analytic and
lower semi-analytic with $\mathbf{1}_A \le \mathbf{1}_C$ pointwise, then there exists a measurable
set $B \subseteq X$ such that $\mathbf{1}_A \le \mathbf{1}_B \le \mathbf{1}_C$ pointwise on $X$. -/
theorem exists_measurableSet_indicator_between
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {A C : Set X}
    (hu : UpperSemianalytic (A.indicator (1 : X → ℝ)))
    (hl : LowerSemianalytic (C.indicator (1 : X → ℝ)))
    (hle : ∀ x : X, A.indicator (1 : X → ℝ) x ≤ C.indicator (1 : X → ℝ) x) :
    ∃ B : Set X, MeasurableSet B ∧
      (∀ x : X, A.indicator (1 : X → ℝ) x ≤ B.indicator (1 : X → ℝ) x) ∧
      ∀ x : X, B.indicator (1 : X → ℝ) x ≤ C.indicator (1 : X → ℝ) x := by
  have hAC : A ⊆ C := fun x hxA ↦ by
    by_contra hxC
    have h : (1 : ℝ) ≤ 0 := by simpa [hxA, hxC] using hle x
    linarith
  obtain ⟨B, hB_meas, hAB, hBC⟩ :=
    (upperSemianalytic_indicator_one_iff.mp hu).exists_measurableSet_subset_of_isBorelCoanalytic
      (lowerSemianalytic_indicator_one_iff.mp hl) hAC
  refine ⟨B, hB_meas, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) x
  · exact Set.indicator_le_indicator_of_subset hBC (fun _ ↦ zero_le_one) x

/-- **Real-valued analytic sandwich**: if $X$ is a standard Borel space, $u : X \to \mathbb{R}$ is
upper semi-analytic, $l : X \to \mathbb{R}$ is lower semi-analytic, and $u(x) \le l(x)$ for every
$x \in X$, then there exists a Borel measurable function $f : X \to \mathbb{R}$ such that
$u(x) \le f(x) \le l(x)$ for every $x \in X$. -/
theorem exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {u l : X → ℝ}
    (hu : UpperSemianalytic u) (hl : LowerSemianalytic l) (hle : ∀ x : X, u x ≤ l x) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x : X, u x ≤ f x) ∧ ∀ x : X, f x ≤ l x := by
  obtain ⟨F, hF_meas, huF, hFl⟩ :=
    exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic
      (upperSemianalytic_coe_real_iff.mpr hu) (lowerSemianalytic_coe_real_iff.mpr hl)
      fun x ↦ EReal.coe_le_coe_iff.mpr (hle x)
  refine ⟨fun x ↦ (F x).toReal, hF_meas.ereal_toReal, fun x ↦ ?_, fun x ↦ ?_⟩
  · have htop : F x ≠ ⊤ := ((hFl x).trans_lt (EReal.coe_lt_top (l x))).ne
    simpa using EReal.toReal_le_toReal (huF x) (EReal.coe_ne_bot (u x)) htop
  · have hbot : F x ≠ ⊥ := ((EReal.bot_lt_coe (u x)).trans_le (huF x)).ne'
    simpa using EReal.toReal_le_toReal (hFl x) hbot (EReal.coe_ne_top (l x))

/-- Specializing the real analytic sandwich theorem to $u = l = f$ directly yields Borel
measurability of any function $f : X \to \mathbb{R}$ on a standard Borel space that is
simultaneously upper and lower semi-analytic. -/
theorem measurable_of_upperSemianalytic_of_lowerSemianalytic_sandwich
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {f : X → ℝ}
    (hu : UpperSemianalytic f) (hl : LowerSemianalytic f) :
    Measurable f := by
  obtain ⟨g, hg_meas, hfg, hgf⟩ :=
    exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic hu hl fun _ ↦ le_rfl
  convert hg_meas using 1
  exact funext fun x ↦ le_antisymm (hfg x) (hgf x)

/-- Specializing the extended-real analytic sandwich theorem to $u = l = f$ directly yields Borel
measurability of any function $f : X \to [-\infty, \infty]$ on a standard Borel space that is
simultaneously upper and lower semi-analytic. -/
theorem measurable_ereal_of_upperSemianalytic_of_lowerSemianalytic_sandwich
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {f : X → EReal}
    (hu : UpperSemianalytic f) (hl : LowerSemianalytic f) :
    Measurable f := by
  obtain ⟨g, hg_meas, hfg, hgf⟩ :=
    exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic hu hl fun _ ↦ le_rfl
  convert hg_meas using 1
  exact funext fun x ↦ le_antisymm (hfg x) (hgf x)

end AnalyticSandwich

section NovikovMajoration

/-- **Novikov Borel majorant for extended-real functions**: if $X$ is a standard Borel space and
$u : X \to [-\infty, \infty]$ is upper semi-analytic with $u(x) \ne \infty$ for every $x \in X$,
then there exists a Borel measurable function $f : X \to \mathbb{R}$ such that
$u(x) \le (f(x) : [-\infty, \infty])$ for every $x \in X$. -/
theorem exists_measurable_real_ge_of_upperSemianalytic_ne_top
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {u : X → EReal}
    (hu : UpperSemianalytic u) (htop : ∀ x : X, u x ≠ ⊤) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x : X, u x ≤ (f x : EReal) := by
  let A : ℕ → Set X := fun n ↦ {x : X | u x ≤ (((n + 1 : ℕ) : ℝ) : EReal)}
  have hA_co : ∀ n : ℕ, IsBorelCoanalytic (A n) :=
    fun n ↦ hu.isBorelCoanalytic_le (((n + 1 : ℕ) : ℝ) : EReal)
  have hA_cov : (⋃ n : ℕ, A n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq]
    induction hx : u x with
    | bot => exact ⟨0, bot_le⟩
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, EReal.coe_le_coe_iff.mpr (hn.trans (by norm_cast; omega))⟩
    | top => exact absurd hx (htop x)
  obtain ⟨B, hB_meas, hBA, hB_cov⟩ :=
    IsBorelCoanalytic.exists_measurableSet_iUnion_eq_univ hA_co hA_cov
  classical
  have hcov : ∀ x : X, ∃ n : ℕ, x ∈ B n := fun x ↦
    Set.mem_iUnion.mp (hB_cov.symm ▸ Set.mem_univ x)
  let k : X → ℕ := fun x ↦ Nat.find (hcov x)
  have hk_meas : Measurable k := by
    refine measurable_to_countable' fun m ↦ ?_
    have heq : k ⁻¹' {m} = B m ∩ ⋂ j : Fin m, (B j.1)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, k, Nat.find_eq_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun ⟨hxm, hlt⟩ ↦ ⟨hxm, fun j ↦ hlt j.1 j.2⟩,
        fun ⟨hxm, hlt⟩ ↦ ⟨hxm, fun j hj ↦ hlt ⟨j, hj⟩⟩⟩
    exact heq ▸ (hB_meas m).inter (MeasurableSet.iInter fun j ↦ (hB_meas j.1).compl)
  refine ⟨fun x ↦ ((k x + 1 : ℕ) : ℝ),
    (measurable_from_top : Measurable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)).comp hk_meas, fun x ↦ ?_⟩
  exact hBA (k x) (Nat.find_spec (hcov x))

/-- **Novikov Borel majorant**: if $X$ is a standard Borel space and $u : X \to \mathbb{R}$ is upper
semi-analytic, then there exists a Borel measurable function $f : X \to \mathbb{R}$ such that
$u(x) \le f(x)$ for every $x \in X$. -/
theorem exists_measurable_ge_of_upperSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {u : X → ℝ}
    (hu : UpperSemianalytic u) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x : X, u x ≤ f x := by
  obtain ⟨f, hf_meas, huf⟩ :=
    exists_measurable_real_ge_of_upperSemianalytic_ne_top
      (upperSemianalytic_coe_real_iff.mpr hu) fun x ↦ EReal.coe_ne_top (u x)
  exact ⟨f, hf_meas, fun x ↦ EReal.coe_le_coe_iff.mp (huf x)⟩

/-- **Novikov Borel minorant for extended-real functions**: if $X$ is a standard Borel space and
$l : X \to [-\infty, \infty]$ is lower semi-analytic with $l(x) \ne -\infty$ for every $x \in X$,
then there exists a Borel measurable function $f : X \to \mathbb{R}$ such that
$(f(x) : [-\infty, \infty]) \le l(x)$ for every $x \in X$. -/
theorem exists_measurable_real_le_of_lowerSemianalytic_ne_bot
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {l : X → EReal}
    (hl : LowerSemianalytic l) (hbot : ∀ x : X, l x ≠ ⊥) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x : X, (f x : EReal) ≤ l x := by
  obtain ⟨g, hg_meas, hgl⟩ :=
    exists_measurable_real_ge_of_upperSemianalytic_ne_top hl.neg_ereal
      fun x ↦ by simpa [EReal.neg_eq_top_iff] using hbot x
  refine ⟨fun x ↦ -g x, hg_meas.neg, fun x ↦ ?_⟩
  rw [EReal.coe_neg]
  exact EReal.neg_le_of_neg_le (hgl x)

/-- **Novikov Borel minorant**: if $X$ is a standard Borel space and $l : X \to \mathbb{R}$ is lower
semi-analytic, then there exists a Borel measurable function $f : X \to \mathbb{R}$ such that
$f(x) \le l(x)$ for every $x \in X$. -/
theorem exists_measurable_le_of_lowerSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {l : X → ℝ}
    (hl : LowerSemianalytic l) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ x : X, f x ≤ l x := by
  obtain ⟨g, hg_meas, hgl⟩ := exists_measurable_ge_of_upperSemianalytic hl.neg_real
  exact ⟨fun x ↦ -g x, hg_meas.neg, fun x ↦ neg_le.mp (hgl x)⟩

/-- **Extended finite-interpolator analytic sandwich**: if $X$ is a standard Borel space,
$u : X \to [-\infty, \infty]$ is upper semi-analytic with $u(x) \ne \infty$ everywhere,
$l : X \to [-\infty, \infty]$ is lower semi-analytic with $l(x) \ne -\infty$ everywhere, and
$u(x) \le l(x)$ for every $x \in X$, then there exists a finite real-valued Borel measurable
function $f : X \to \mathbb{R}$ satisfying $u(x) \le (f(x) : [-\infty, \infty]) \le l(x)$ for every
$x \in X$. -/
theorem exists_measurable_real_between_of_upperSemianalytic_of_lowerSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {u l : X → EReal}
    (hu : UpperSemianalytic u) (hl : LowerSemianalytic l)
    (htop : ∀ x : X, u x ≠ ⊤) (hbot : ∀ x : X, l x ≠ ⊥) (hle : ∀ x : X, u x ≤ l x) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x : X, u x ≤ (f x : EReal)) ∧
      ∀ x : X, (f x : EReal) ≤ l x := by
  obtain ⟨F, hF_meas, huF, hFl⟩ :=
    exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic hu hl hle
  obtain ⟨mPos, hmPos_meas, hu_mPos⟩ :=
    exists_measurable_real_ge_of_upperSemianalytic_ne_top hu htop
  obtain ⟨mNeg, hmNeg_meas, hmNeg_l⟩ :=
    exists_measurable_real_le_of_lowerSemianalytic_ne_bot hl hbot
  let B : X → ℝ := fun x ↦ max |mPos x| |mNeg x|
  have hB_meas : Measurable B :=
    (continuous_abs.measurable.comp hmPos_meas).max (continuous_abs.measurable.comp hmNeg_meas)
  let G : X → EReal :=
    fun x ↦ max ((-B x : ℝ) : EReal) (min (F x) (B x : EReal))
  have hG_meas : Measurable G :=
    hB_meas.neg.coe_real_ereal.max (hF_meas.min hB_meas.coe_real_ereal)
  have hG_bot : ∀ x : X, G x ≠ ⊥ := fun x ↦
    ((EReal.bot_lt_coe (-B x)).trans_le (le_max_left _ _)).ne'
  have hG_top : ∀ x : X, G x ≠ ⊤ := fun x ↦ by
    have hB_nonneg : 0 ≤ B x := (abs_nonneg _).trans (le_max_left _ _)
    have hle_B : G x ≤ (B x : EReal) :=
      max_le (EReal.coe_le_coe_iff.mpr (by linarith)) (min_le_right _ _)
    exact (hle_B.trans_lt (EReal.coe_lt_top (B x))).ne
  refine ⟨fun x ↦ (G x).toReal, hG_meas.ereal_toReal, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [EReal.coe_toReal (hG_top x) (hG_bot x)]
    have hu_B : u x ≤ (B x : EReal) :=
      (hu_mPos x).trans (EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans (le_max_left _ _)))
    exact (le_min (huF x) hu_B).trans (le_max_right _ _)
  · rw [EReal.coe_toReal (hG_top x) (hG_bot x)]
    have hB_l : ((-B x : ℝ) : EReal) ≤ l x := by
      have hneg : -B x ≤ mNeg x := by
        have h1 : |mNeg x| ≤ B x := le_max_right _ _
        have h2 : -|mNeg x| ≤ mNeg x := neg_abs_le _
        linarith
      exact (EReal.coe_le_coe_iff.mpr hneg).trans (hmNeg_l x)
    exact max_le hB_l ((min_le_left _ _).trans (hFl x))

end NovikovMajoration

section ConcreteWitnesses

/-- Concrete non-vacuity witness on $\mathbb{R}$ for the extended-real analytic sandwich theorem
between $u(x) = 0$ on $[0, 1]$ ($-\infty$ outside $[0, 1]$) and $l(x) = 1$ on $[-1, 2]$
($+\infty$ outside $[-1, 2]$). -/
theorem exists_measurable_ereal_between_Icc_bot_top :
    ∃ f : ℝ → EReal, Measurable f ∧
      (∀ x : ℝ, (if x ∈ Set.Icc (0 : ℝ) 1 then (0 : EReal) else ⊥) ≤ f x) ∧
      ∀ x : ℝ, f x ≤ (if x ∈ Set.Icc (-1 : ℝ) 2 then (1 : EReal) else ⊤) := by
  classical
  have hu : UpperSemianalytic
      (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((0 : ℝ) : EReal) else ⊥) :=
    (upperSemianalytic_const (0 : ℝ)).ite_coe_bot_of_measurableSet isClosed_Icc.measurableSet
  have hl : LowerSemianalytic
      (fun x : ℝ ↦ if x ∈ Set.Icc (-1 : ℝ) 2 then ((1 : ℝ) : EReal) else ⊤) :=
    (lowerSemianalytic_const (1 : ℝ)).ite_coe_top_of_measurableSet isClosed_Icc.measurableSet
  refine exists_measurable_ereal_between_of_upperSemianalytic_of_lowerSemianalytic
    (by simpa using hu) (by simpa using hl) fun x ↦ ?_
  split_ifs
  · exact zero_le_one
  · exact le_top
  · exact bot_le
  · exact bot_le

/-- Concrete non-vacuity witness on $\mathbb{R}$ for the real analytic sandwich theorem between the
quadratic bounds $x \mapsto -x^2 - 1$ and $x \mapsto x^2 + 1$. -/
theorem exists_measurable_between_neg_sq_sub_one_and_sq_add_one :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x : ℝ, -x ^ 2 - 1 ≤ f x) ∧
      ∀ x : ℝ, f x ≤ x ^ 2 + 1 := by
  have hu : UpperSemianalytic (fun x : ℝ ↦ -x ^ 2 - 1) :=
    (((continuous_id.pow 2).neg).sub continuous_const).measurable.upperSemianalytic
  have hl : LowerSemianalytic (fun x : ℝ ↦ x ^ 2 + 1) :=
    ((continuous_id.pow 2).add continuous_const).measurable.lowerSemianalytic
  exact exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic hu hl fun x ↦ by
    nlinarith [sq_nonneg x]

/-- Concrete non-vacuity witness on $\mathbb{R}$ for the analytic sandwich theorem between the
compact-interval indicators $\mathbf{1}_{[0, 1]}$ and $\mathbf{1}_{[-1, 2]}$. -/
theorem exists_measurable_between_Icc_indicator_real :
    ∃ f : ℝ → ℝ, Measurable f ∧
      (∀ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x ≤ f x) ∧
      ∀ x : ℝ, f x ≤ (Set.Icc (-1 : ℝ) 2).indicator (1 : ℝ → ℝ) x := by
  refine exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic
    (measurable_const.indicator isClosed_Icc.measurableSet).upperSemianalytic
    (measurable_const.indicator isClosed_Icc.measurableSet).lowerSemianalytic fun x ↦ ?_
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le_one) x
  rintro y ⟨hy0, hy1⟩
  exact ⟨by linarith, by linarith⟩

/-- Concrete non-vacuity witness on $\mathbb{R}$ for Novikov's Borel majorant theorem applied to
the unbounded upper semi-analytic parabola $x \mapsto x^2$. -/
theorem exists_measurable_ge_sq_real :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ x : ℝ, x ^ 2 ≤ f x :=
  exists_measurable_ge_of_upperSemianalytic
    (continuous_id.pow 2).measurable.upperSemianalytic

/-- Concrete non-vacuity witness on $\mathbb{R}$ for the extended finite-interpolator sandwich
theorem between $u(x) = 0$ on $[0, 1]$ ($-\infty$ outside $[0, 1]$) and $l(x) = 1$ on $[-1, 2]$
($+\infty$ outside $[-1, 2]$). -/
theorem exists_measurable_real_between_Icc_bot_top :
    ∃ f : ℝ → ℝ, Measurable f ∧
      (∀ x : ℝ, (if x ∈ Set.Icc (0 : ℝ) 1 then (0 : EReal) else ⊥) ≤ (f x : EReal)) ∧
      ∀ x : ℝ, (f x : EReal) ≤ (if x ∈ Set.Icc (-1 : ℝ) 2 then (1 : EReal) else ⊤) := by
  classical
  have hu : UpperSemianalytic
      (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((0 : ℝ) : EReal) else ⊥) :=
    (upperSemianalytic_const (0 : ℝ)).ite_coe_bot_of_measurableSet isClosed_Icc.measurableSet
  have hl : LowerSemianalytic
      (fun x : ℝ ↦ if x ∈ Set.Icc (-1 : ℝ) 2 then ((1 : ℝ) : EReal) else ⊤) :=
    (lowerSemianalytic_const (1 : ℝ)).ite_coe_top_of_measurableSet isClosed_Icc.measurableSet
  refine exists_measurable_real_between_of_upperSemianalytic_of_lowerSemianalytic
    (by simpa using hu) (by simpa using hl)
    (fun x ↦ by split_ifs <;> simp)
    (fun x ↦ by split_ifs; exacts [EReal.coe_one ▸ EReal.coe_ne_bot 1, top_ne_bot])
    fun x ↦ ?_
  split_ifs
  · exact zero_le_one
  · exact le_top
  · exact bot_le
  · exact bot_le

end ConcreteWitnesses

end Papers.arxiv_2603_19973
