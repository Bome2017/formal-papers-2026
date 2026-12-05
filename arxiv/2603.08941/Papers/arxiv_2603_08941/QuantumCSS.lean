module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Mor Weiss, "Zero-knowledge
   and Quantum CSS Codes Are Equivalent", arXiv:2603.08941 (v1),
   https://arxiv.org/abs/2603.08941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyTestable
public import PaperLib.InformationTheory.QuantumCode.CSS
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2603_08941.Preliminaries

/-!
# Section 2.2: Quantum CSS Codes

This module formalizes Section 2.2 (`\label{s:css}`, Definition 2.3 `\label{d:quantum_code}`) of
Noga Ron-Zewi and Mor Weiss, *"A Note on the Equivalence Between Zero-knowledge and Quantum CSS
Codes"* (`arXiv:2603.08941v1`, lines 141–148):

1. **Subspace-pair formulation of Quantum CSS codes** (Definition 2.3):
   * `IsCSSCode C_X C_Z`: dual-code orthogonality $\langle c, c' \rangle = 0$ for all
     $c \in C_X^\perp$ and $c' \in C_Z^\perp$, and its equivalence with $C_Z^\perp \subseteq C_X$
     and $C_X^\perp \subseteq C_Z$.
   * `cssLogicalDim`, `cssRate`, `cssDistX`, `cssDistZ`, and `cssDist`: the CSS logical dimension
     $\dim(C_X) - \dim(C_Z^\perp)$, the rate
     $\frac{\dim(C_X) - \dim(C_Z^\perp)}{n} = \frac{\dim(C_Z) - \dim(C_X^\perp)}{n}$
     (`cssRate_eq_comm_fin`), and the $X$-, $Z$-, and overall minimum distances $d_X$, $d_Z$, and
     $d = \min\{d_X, d_Z\}$.
2. **Interoperability with `TauCeti.CSSCode`** (`PaperLib.InformationTheory.QuantumCode.CSS`):
   * `euclideanDual_codeZ_eq_stabX`, `euclideanDual_codeX_eq_stabZ`, `isCSSCode_codeX_codeZ`,
     `cssLogicalDim_codeX_codeZ`, `cssDistX_codeX_codeZ`, `cssDistZ_codeX_codeZ`, and
     `cssDist_codeX_codeZ`: every parity-check-presented `Q : TauCeti.CSSCode F (Fin n) ρX ρZ`
     induces a subspace-pair CSS code `(Q.codeX, Q.codeZ)` with matching logical dimension and
     distances.
3. **Non-degenerate binary CSS witnesses**:
   * `isCSSCode_steane`, `cssLogicalDim_steane`, `cssDistX_steane`, `cssDistZ_steane`, and
     `cssDist_steane`: the Steane $\llbracket 7, 1, 3 \rrbracket$ binary CSS code over
     $\mathrm{ZMod}\ 2$ with proper check codes $C_X = C_Z \ne \top$, logical dimension $1$, and
     $d_X = d_Z = d = 3$.
   * `isCSSCode_top_singleParityCheck_fin_three_zmod_two`,
     `cssLogicalDim_top_singleParityCheck_fin_three_zmod_two`,
     `cssDistX_top_singleParityCheck_fin_three_zmod_two`, and
     `cssDistZ_top_singleParityCheck_fin_three_zmod_two`: concrete binary CSS code
     $(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\ (\mathrm{Fin}\ 3))$ on
     $\mathrm{Fin}\ 3 \to \mathrm{ZMod}\ 2$.

## Main declarations

* `Papers.arxiv_2603_08941.IsCSSCode`, `Papers.arxiv_2603_08941.cssLogicalDim`,
  `Papers.arxiv_2603_08941.cssRate`, `Papers.arxiv_2603_08941.cssDistX`,
  `Papers.arxiv_2603_08941.cssDistZ`, `Papers.arxiv_2603_08941.cssDist`,
  `Papers.arxiv_2603_08941.cssRate_eq_comm_fin`: quantum CSS codes, rate symmetry, and distances.
* `Papers.arxiv_2603_08941.isCSSCode_codeX_codeZ`,
  `Papers.arxiv_2603_08941.cssLogicalDim_codeX_codeZ`,
  `Papers.arxiv_2603_08941.cssDistX_codeX_codeZ`,
  `Papers.arxiv_2603_08941.cssDistZ_codeX_codeZ`,
  `Papers.arxiv_2603_08941.cssDist_codeX_codeZ`: interoperability with `TauCeti.CSSCode`.
* `Papers.arxiv_2603_08941.isCSSCode_steane`, `Papers.arxiv_2603_08941.cssLogicalDim_steane`,
  `Papers.arxiv_2603_08941.cssDistX_steane`, `Papers.arxiv_2603_08941.cssDistZ_steane`,
  `Papers.arxiv_2603_08941.cssDist_steane`: non-degenerate Steane $\llbracket 7, 1, 3 \rrbracket$
  CSS witness.

## Source correspondence

* `main.tex` (`arXiv:2603.08941v1`, Section 2.2 `\label{s:css}`):
  * Definition 2.3 (`\label{d:quantum_code}`, lines 145–148):
    `IsCSSCode`, `cssLogicalDim`, `cssRate`, `cssDistX`, `cssDistZ`, `cssDist`,
    `cssRate_eq_comm_fin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2603_08941

/-! ### 1. Section 2.2: Quantum CSS Codes (`\label{s:css}`, Definition 2.3) -/

section QuantumCSSCodes

variable {F : Type*} [Field F] {n : ℕ}

/-- A *Calderbank–Shor–Steane (CSS) quantum code* is a pair of linear codes
$C_X, C_Z \subseteq \mathbb{F}^n$ whose dual codes $C_X^\perp$ and $C_Z^\perp$ are mutually
orthogonal ($\langle c, c' \rangle = 0$ for all $c \in C_X^\perp$ and $c' \in C_Z^\perp$). -/
def IsCSSCode (C_X C_Z : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ c ∈ C_X.euclideanDual, ∀ c' ∈ C_Z.euclideanDual, c ⬝ᵥ c' = 0

/-- Definitional expansion of `IsCSSCode`. -/
theorem isCSSCode_def (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    IsCSSCode C_X C_Z =
      (∀ c ∈ C_X.euclideanDual, ∀ c' ∈ C_Z.euclideanDual, c ⬝ᵥ c' = 0) := rfl

/-- Characterization of `IsCSSCode` in terms of dual-code orthogonality. -/
@[grind =]
theorem isCSSCode_iff {C_X C_Z : TauCeti.LinearCode F (Fin n)} :
    IsCSSCode C_X C_Z ↔ ∀ c ∈ C_X.euclideanDual, ∀ c' ∈ C_Z.euclideanDual, c ⬝ᵥ c' = 0 :=
  Iff.rfl

/-- Symmetry of the CSS orthogonality condition: $(C_X, C_Z)$ is a CSS code if and only if
$(C_Z, C_X)$ is a CSS code. -/
theorem IsCSSCode.symm {C_X C_Z : TauCeti.LinearCode F (Fin n)} (h : IsCSSCode C_X C_Z) :
    IsCSSCode C_Z C_X :=
  fun c hc c' hc' ↦ by rw [dotProduct_comm, h c' hc' c hc]

/-- A pair $(C_X, C_Z)$ is a CSS code if and only if $C_Z^\perp \subseteq C_X$. -/
theorem isCSSCode_iff_euclideanDual_le_right {C_X C_Z : TauCeti.LinearCode F (Fin n)} :
    IsCSSCode C_X C_Z ↔ C_Z.euclideanDual ≤ C_X := by
  conv_rhs => rw [← Submodule.euclideanDual_euclideanDual C_X]
  refine ⟨fun h c' hc' ↦ Submodule.mem_euclideanDual.mpr fun c hc ↦ h c hc c' hc',
    fun h c hc c' hc' ↦ Submodule.mem_euclideanDual.mp (h hc') c hc⟩

/-- A pair $(C_X, C_Z)$ is a CSS code if and only if $C_X^\perp \subseteq C_Z$. -/
theorem isCSSCode_iff_euclideanDual_le_left {C_X C_Z : TauCeti.LinearCode F (Fin n)} :
    IsCSSCode C_X C_Z ↔ C_X.euclideanDual ≤ C_Z :=
  ⟨fun h ↦ isCSSCode_iff_euclideanDual_le_right.mp h.symm,
    fun h ↦ (isCSSCode_iff_euclideanDual_le_right.mpr h).symm⟩

/-- For a CSS code $(C_X, C_Z)$, $C_Z^\perp \subseteq C_X$. -/
theorem IsCSSCode.euclideanDual_le_right {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) : C_Z.euclideanDual ≤ C_X :=
  isCSSCode_iff_euclideanDual_le_right.mp h

/-- For a CSS code $(C_X, C_Z)$, $C_X^\perp \subseteq C_Z$. -/
theorem IsCSSCode.euclideanDual_le_left {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) : C_X.euclideanDual ≤ C_Z :=
  isCSSCode_iff_euclideanDual_le_left.mp h

/-- For a CSS code $(C_X, C_Z)$, $\dim C_Z^\perp \le \dim C_X$. -/
theorem IsCSSCode.finrank_euclideanDual_le_left {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) :
    Module.finrank F C_Z.euclideanDual ≤ Module.finrank F C_X :=
  Submodule.finrank_mono h.euclideanDual_le_right

/-- For a CSS code $(C_X, C_Z)$, $\dim C_X^\perp \le \dim C_Z$. -/
theorem IsCSSCode.finrank_euclideanDual_le_right {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) :
    Module.finrank F C_X.euclideanDual ≤ Module.finrank F C_Z :=
  Submodule.finrank_mono h.euclideanDual_le_left

/-- The logical dimension $\dim(C_X) - \dim(C_Z^\perp)$ of a CSS pair $(C_X, C_Z)$. -/
def cssLogicalDim (C_X C_Z : TauCeti.LinearCode F (Fin n)) : ℕ :=
  Module.finrank F C_X - Module.finrank F C_Z.euclideanDual

/-- Definitional expansion of `cssLogicalDim`. -/
theorem cssLogicalDim_def (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssLogicalDim C_X C_Z = Module.finrank F C_X - Module.finrank F C_Z.euclideanDual := rfl

/-- The logical dimension of any CSS pair $(C_X, C_Z)$ in $\mathbb{F}^n$ is at most $n$. -/
theorem cssLogicalDim_le_card (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssLogicalDim C_X C_Z ≤ n := by
  have hle : Module.finrank F C_X ≤ n := by
    calc Module.finrank F C_X
      _ ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le C_X
      _ = n := Module.finrank_fin_fun F
  rw [cssLogicalDim_def]
  omega

/-- For a CSS code $(C_X, C_Z)$, $\dim(C_X) - \dim(C_Z^\perp) = \dim(C_Z) - \dim(C_X^\perp)$. -/
theorem IsCSSCode.cssLogicalDim_eq_comm {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) :
    cssLogicalDim C_X C_Z = cssLogicalDim C_Z C_X := by
  have hX := Submodule.finrank_add_finrank_euclideanDual C_X
  have hZ := Submodule.finrank_add_finrank_euclideanDual C_Z
  have hle1 := h.finrank_euclideanDual_le_left
  have hle2 := h.finrank_euclideanDual_le_right
  rw [cssLogicalDim_def, cssLogicalDim_def]
  omega

/-- The rate $\frac{\dim(C_X) - \dim(C_Z^\perp)}{n}$ of a CSS code
$(C_X, C_Z) \subseteq \mathbb{F}^n$. -/
def cssRate (C_X C_Z : TauCeti.LinearCode F (Fin n)) : ℝ :=
  ((Module.finrank F C_X : ℝ) - (Module.finrank F C_Z.euclideanDual : ℝ)) / (n : ℝ)

/-- Definitional expansion of `cssRate`. -/
theorem cssRate_def (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssRate C_X C_Z =
      ((Module.finrank F C_X : ℝ) - (Module.finrank F C_Z.euclideanDual : ℝ)) / (n : ℝ) := rfl

/-- For a CSS code $(C_X, C_Z)$, the rate equals `(cssLogicalDim C_X C_Z : ℝ) / (n : ℝ)`. -/
theorem IsCSSCode.cssRate_eq_cssLogicalDim_div {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) :
    cssRate C_X C_Z = (cssLogicalDim C_X C_Z : ℝ) / (n : ℝ) := by
  rw [cssRate_def, cssLogicalDim_def, Nat.cast_sub h.finrank_euclideanDual_le_left]

/-- Rate symmetry for CSS codes: `cssRate C_X C_Z = cssRate C_Z C_X`. -/
theorem IsCSSCode.cssRate_eq_comm {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) :
    cssRate C_X C_Z = cssRate C_Z C_X := by
  rw [h.cssRate_eq_cssLogicalDim_div, h.symm.cssRate_eq_cssLogicalDim_div, h.cssLogicalDim_eq_comm]

/-- Rate symmetry for CSS codes in $\mathbb{F}^n$:
for any CSS code $(C_X, C_Z)$ in $\mathbb{F}^n$,
$\frac{\dim(C_X) - \dim(C_Z^\perp)}{n} = \frac{\dim(C_Z) - \dim(C_X^\perp)}{n}$. -/
theorem cssRate_eq_comm_fin {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) :
    ((Module.finrank F C_X : ℝ) - (Module.finrank F C_Z.euclideanDual : ℝ)) / (n : ℝ) =
      ((Module.finrank F C_Z : ℝ) - (Module.finrank F C_X.euclideanDual : ℝ)) / (n : ℝ) := by
  simpa [cssRate_def] using h.cssRate_eq_comm

/-- If $C_X$ has strictly larger dimension than $C_Z^\perp$, then $C_X \setminus C_Z^\perp$ is
nonempty. -/
theorem nonempty_sdiff_euclideanDual_right {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (hdim : 0 < cssLogicalDim C_X C_Z) :
    ((C_X : Set (Fin n → F)) \ (C_Z.euclideanDual : Set (Fin n → F))).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Ne, Set.sdiff_eq_empty, SetLike.coe_subset_coe]
  intro hsub
  have hle : Module.finrank F C_X ≤ Module.finrank F C_Z.euclideanDual :=
    Submodule.finrank_mono hsub
  rw [cssLogicalDim_def] at hdim
  omega

/-- If a CSS code $(C_X, C_Z)$ has positive logical dimension, then $C_Z \setminus C_X^\perp$ is
nonempty. -/
theorem IsCSSCode.nonempty_sdiff_euclideanDual_left {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) (hdim : 0 < cssLogicalDim C_X C_Z) :
    ((C_Z : Set (Fin n → F)) \ (C_X.euclideanDual : Set (Fin n → F))).Nonempty := by
  rw [h.cssLogicalDim_eq_comm] at hdim
  exact nonempty_sdiff_euclideanDual_right hdim

/-- The $X$-distance $d_X = \min_{c \in C_X \setminus C_Z^\perp} \mathrm{wt}(c)$ of a CSS pair
$(C_X, C_Z)$. -/
def cssDistX [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) : ℕ :=
  sInf (hammingNorm '' ((C_X : Set (Fin n → F)) \ (C_Z.euclideanDual : Set (Fin n → F))))

/-- The $Z$-distance $d_Z = \min_{c \in C_Z \setminus C_X^\perp} \mathrm{wt}(c)$ of a CSS pair
$(C_X, C_Z)$. -/
def cssDistZ [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) : ℕ :=
  sInf (hammingNorm '' ((C_Z : Set (Fin n → F)) \ (C_X.euclideanDual : Set (Fin n → F))))

/-- The CSS distance $d = \min \{d_X, d_Z\}$ of $(C_X, C_Z)$. -/
def cssDist [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) : ℕ :=
  min (cssDistX C_X C_Z) (cssDistZ C_X C_Z)

/-- The CSS distance $d$ is at most $d_X$. -/
theorem cssDist_le_cssDistX [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssDist C_X C_Z ≤ cssDistX C_X C_Z :=
  Nat.min_le_left _ _

/-- The CSS distance $d$ is at most $d_Z$. -/
theorem cssDist_le_cssDistZ [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssDist C_X C_Z ≤ cssDistZ C_X C_Z :=
  Nat.min_le_right _ _

/-- The $Z$-distance of $(C_X, C_Z)$ equals the $X$-distance of $(C_Z, C_X)$. -/
theorem cssDistZ_eq_cssDistX_swap [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssDistZ C_X C_Z = cssDistX C_Z C_X := rfl

/-- For any CSS pair $(C_X, C_Z)$ in $\mathbb{F}^n$, $d_X(C_X, C_Z) \le n$. -/
theorem cssDistX_le_card [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssDistX C_X C_Z ≤ n := by
  by_cases hne : ((C_X : Set (Fin n → F)) \ (C_Z.euclideanDual : Set (Fin n → F))).Nonempty
  · obtain ⟨c, hc⟩ := hne
    calc cssDistX C_X C_Z
      _ ≤ hammingNorm c := Nat.sInf_le ⟨c, hc, rfl⟩
      _ ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
      _ = n := Fintype.card_fin n
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [cssDistX, hne]

/-- For any CSS pair $(C_X, C_Z)$ in $\mathbb{F}^n$, $d(C_X, C_Z) \le n$. -/
theorem cssDist_le_card [DecidableEq F] (C_X C_Z : TauCeti.LinearCode F (Fin n)) :
    cssDist C_X C_Z ≤ n :=
  (cssDist_le_cssDistX C_X C_Z).trans (cssDistX_le_card C_X C_Z)

/-- Whenever $\dim(C_X) - \dim(C_Z^\perp) > 0$, $m < d_X(C_X, C_Z)$ holds if and only if every
$c \in C_X \setminus C_Z^\perp$ has Hamming weight $\mathrm{wt}(c) > m$. -/
theorem lt_cssDistX_iff [DecidableEq F] {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (hdim : 0 < cssLogicalDim C_X C_Z) {m : ℕ} :
    m < cssDistX C_X C_Z ↔ ∀ c ∈ C_X, c ∉ C_Z.euclideanDual → m < hammingNorm c := by
  have hne : (hammingNorm '' ((C_X : Set (Fin n → F)) \
      (C_Z.euclideanDual : Set (Fin n → F)))).Nonempty :=
    (nonempty_sdiff_euclideanDual_right hdim).image hammingNorm
  refine ⟨fun hlt c hcX hcZ ↦ hlt.trans_le (Nat.sInf_le ⟨c, ⟨hcX, hcZ⟩, rfl⟩), fun hall ↦ ?_⟩
  obtain ⟨c, ⟨hcX, hcZ⟩, hEq⟩ := Nat.sInf_mem hne
  change m < sInf (hammingNorm '' ((C_X : Set (Fin n → F)) \
    (C_Z.euclideanDual : Set (Fin n → F))))
  rw [← hEq]
  exact hall c hcX hcZ

/-- For a CSS code $(C_X, C_Z)$ with positive logical dimension, $m < d_Z(C_X, C_Z)$ holds if and
only if every $c \in C_Z \setminus C_X^\perp$ has Hamming weight $\mathrm{wt}(c) > m$. -/
theorem IsCSSCode.lt_cssDistZ_iff [DecidableEq F] {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) (hdim : 0 < cssLogicalDim C_X C_Z) {m : ℕ} :
    m < cssDistZ C_X C_Z ↔ ∀ c ∈ C_Z, c ∉ C_X.euclideanDual → m < hammingNorm c := by
  rw [cssDistZ_eq_cssDistX_swap]
  have hdim' : 0 < cssLogicalDim C_Z C_X := h.cssLogicalDim_eq_comm ▸ hdim
  exact lt_cssDistX_iff hdim'

/-- If $(C_X, C_Z)$ is a CSS code with positive logical dimension and $d_Z(C_X, C_Z) > 1$, then
$C_Z^\perp$ is nontrivial and therefore $\mathrm{cssLogicalDim}(C_X, C_Z) < \dim C_X$. -/
theorem IsCSSCode.cssLogicalDim_lt_finrank_of_one_lt_cssDistZ [DecidableEq F]
    {C_X C_Z : TauCeti.LinearCode F (Fin n)}
    (h : IsCSSCode C_X C_Z) (hdim : 0 < cssLogicalDim C_X C_Z) (hdZ : 1 < cssDistZ C_X C_Z) :
    cssLogicalDim C_X C_Z < Module.finrank F C_X := by
  have hne_bot : C_Z.euclideanDual ≠ ⊥ := by
    intro hbot
    have hZ_top : C_Z = ⊤ := by
      rw [← Submodule.euclideanDual_euclideanDual C_Z, hbot, Submodule.euclideanDual_bot_eq_top]
    have hX_ne_top : C_X.euclideanDual ≠ ⊤ := by
      intro hX_top
      have hX_bot : C_X = ⊥ := by
        rw [← Submodule.euclideanDual_euclideanDual C_X, hX_top, Submodule.euclideanDual_top_eq_bot]
      rw [cssLogicalDim_def, hX_bot, finrank_bot, Nat.zero_sub] at hdim
      exact lt_irrefl 0 hdim
    have hex_i : ∃ i : Fin n, (Pi.single i (1 : F) : Fin n → F) ∉ C_X.euclideanDual := by
      by_contra! hall
      apply hX_ne_top
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : F) : Fin n → F) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ ↦ C_X.euclideanDual.smul_mem (v i) (hall i)
    obtain ⟨i, hi⟩ := hex_i
    have hlt := (h.lt_cssDistZ_iff hdim).mp hdZ (Pi.single i 1)
      (by rw [hZ_top]; exact Submodule.mem_top) hi
    have hwt : hammingNorm (Pi.single i (1 : F) : Fin n → F) ≤ 1 := by
      have hsub : (Finset.univ.filter fun j : Fin n ↦
          (Pi.single i (1 : F) : Fin n → F) j ≠ 0) ⊆ {i} := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_singleton]
        by_contra hji
        exact hj.2 (Pi.single_eq_of_ne hji 1)
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hposZ : 0 < Module.finrank F C_Z.euclideanDual := by
    by_contra! h0
    have hle0 : Module.finrank F C_Z.euclideanDual = 0 := Nat.le_zero.mp h0
    exact hne_bot ((Submodule.finrank_eq_zero).mp hle0)
  have hle := h.finrank_euclideanDual_le_left
  rw [cssLogicalDim_def]
  omega

/-! ### 2. Interoperability with `TauCeti.CSSCode` -/

section TauCetiCSSBridge

variable {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]

/-- For a parity-check-presented CSS code `Q : TauCeti.CSSCode F (Fin n) ρX ρZ`, the Euclidean dual
of `Q.codeZ` is the $X$-stabilizer subspace `Q.stabX`. -/
theorem euclideanDual_codeZ_eq_stabX (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    Q.codeZ.euclideanDual = Q.stabX := by
  rw [TauCeti.CSSCode.codeZ_def, Matrix.checkedBy_def,
    ker_mulVecLin_eq_euclideanDual_range_transpose, Submodule.euclideanDual_euclideanDual,
    TauCeti.CSSCode.stabX_def, TauCeti.generatedBy_eq_range_transpose_mulVecLin]

/-- For a parity-check-presented CSS code `Q : TauCeti.CSSCode F (Fin n) ρX ρZ`, the Euclidean dual
of `Q.codeX` is the $Z$-stabilizer subspace `Q.stabZ`. -/
theorem euclideanDual_codeX_eq_stabZ (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    Q.codeX.euclideanDual = Q.stabZ :=
  euclideanDual_codeZ_eq_stabX Q.dual

/-- Every parity-check-presented CSS code `Q : TauCeti.CSSCode F (Fin n) ρX ρZ` induces a valid
subspace-pair CSS code `(Q.codeX, Q.codeZ)`. -/
theorem isCSSCode_codeX_codeZ (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    IsCSSCode Q.codeX Q.codeZ := by
  rw [isCSSCode_iff_euclideanDual_le_right, euclideanDual_codeZ_eq_stabX]
  exact Q.stabX_le_codeX

/-- The logical dimension `cssLogicalDim Q.codeX Q.codeZ` coincides with `Q.logicalQubits`. -/
@[simp]
theorem cssLogicalDim_codeX_codeZ (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    cssLogicalDim Q.codeX Q.codeZ = Q.logicalQubits := by
  rw [cssLogicalDim_def, euclideanDual_codeZ_eq_stabX, TauCeti.CSSCode.codeX_def,
    TauCeti.CSSCode.stabX_def, Matrix.finrank_checkedBy, Matrix.finrank_generatedBy,
    TauCeti.CSSCode.logicalQubits_def]
  have hrank := Q.rank_add_rank_le
  omega

/-- The $X$-distance `cssDistX Q.codeX Q.codeZ` coincides with `Q.distX`. -/
@[simp]
theorem cssDistX_codeX_codeZ [DecidableEq F] (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    cssDistX Q.codeX Q.codeZ = Q.distX := by
  rw [cssDistX, TauCeti.CSSCode.distX_def, euclideanDual_codeZ_eq_stabX]
  congr 1
  ext d
  simp [Set.mem_image, Set.mem_sdiff, and_assoc]

/-- The $Z$-distance `cssDistZ Q.codeX Q.codeZ` coincides with `Q.distZ`. -/
@[simp]
theorem cssDistZ_codeX_codeZ [DecidableEq F] (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    cssDistZ Q.codeX Q.codeZ = Q.distZ := by
  rw [cssDistZ_eq_cssDistX_swap, ← Q.dual_distX]
  exact cssDistX_codeX_codeZ Q.dual

/-- The minimum distance `cssDist Q.codeX Q.codeZ` coincides with `Q.minDist`. -/
@[simp]
theorem cssDist_codeX_codeZ [DecidableEq F] (Q : TauCeti.CSSCode F (Fin n) ρX ρZ) :
    cssDist Q.codeX Q.codeZ = Q.minDist := by
  rw [cssDist, cssDistX_codeX_codeZ, cssDistZ_codeX_codeZ, TauCeti.CSSCode.minDist_def]

end TauCetiCSSBridge

/-! ### 3. Concrete Binary CSS Code Witnesses -/

/-- Non-degenerate binary CSS code witness: the Steane $\llbracket 7, 1, 3 \rrbracket$ CSS code
on $\mathrm{Fin}\ 7 \to \mathrm{ZMod}\ 2$ (with proper check codes $C_X = C_Z \ne \top$) satisfies
`IsCSSCode`. -/
theorem isCSSCode_steane :
    IsCSSCode InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ :=
  isCSSCode_codeX_codeZ InformationTheory.steaneTauCetiCSSCode

/-- Logical dimension of the Steane $\llbracket 7, 1, 3 \rrbracket$ CSS code is $1$. -/
theorem cssLogicalDim_steane :
    cssLogicalDim InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ = 1 := by
  rw [cssLogicalDim_codeX_codeZ, InformationTheory.logicalQubits_steaneTauCetiCSSCode]

/-- The $X$-distance of the Steane $\llbracket 7, 1, 3 \rrbracket$ CSS code is $3$. -/
theorem cssDistX_steane :
    cssDistX InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ = 3 := by
  rw [cssDistX_codeX_codeZ, InformationTheory.distX_steaneTauCetiCSSCode]

/-- The $Z$-distance of the Steane $\llbracket 7, 1, 3 \rrbracket$ CSS code is $3$. -/
theorem cssDistZ_steane :
    cssDistZ InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ = 3 := by
  rw [cssDistZ_codeX_codeZ, InformationTheory.distZ_steaneTauCetiCSSCode]

/-- The minimum distance of the Steane $\llbracket 7, 1, 3 \rrbracket$ CSS code is $3$. -/
theorem cssDist_steane :
    cssDist InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ = 3 := by
  rw [cssDist_codeX_codeZ, InformationTheory.minDist_steaneTauCetiCSSCode]

/-- Concrete CSS code witness on $\mathrm{Fin}\ 3 \to \mathrm{ZMod}\ 2$:
$(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\ (\mathrm{Fin}\ 3))$ is a CSS code. -/
theorem isCSSCode_top_singleParityCheck_fin_three_zmod_two :
    IsCSSCode (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) := by
  rw [isCSSCode_iff_euclideanDual_le_right]
  exact le_top

/-- Logical dimension of $(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\
(\mathrm{Fin}\ 3))$ is $2$. -/
theorem cssLogicalDim_top_singleParityCheck_fin_three_zmod_two :
    cssLogicalDim (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) = 2 := by
  classical
  have htop : Module.finrank (ZMod 2) (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)) = 3 := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3))
  rw [Fintype.card_fin] at hsum
  have hcard := TauCeti.natCard_singleParityCheckCode (R := ZMod 2) (ι := Fin 3)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hcard
  have hspc : Module.finrank (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) = 2 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
  rw [cssLogicalDim_def, htop]
  omega

/-- The $X$-distance of $(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\
(\mathrm{Fin}\ 3))$ is $1$. -/
theorem cssDistX_top_singleParityCheck_fin_three_zmod_two :
    cssDistX (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) = 1 := by
  have hdim : 0 < cssLogicalDim (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) := by
    rw [cssLogicalDim_top_singleParityCheck_fin_three_zmod_two]; decide
  apply le_antisymm
  · let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
    have he₀_not : e₀ ∉ (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual := by
      rw [TauCeti.euclideanDual_singleParityCheckCode, TauCeti.mem_repetitionCode]
      rintro ⟨a, ha⟩
      have h0 : a = 1 := congrFun ha 0
      have h1 : a = 0 := congrFun ha 1
      exact zero_ne_one (h1.symm.trans h0)
    have hle : cssDistX (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
          TauCeti.LinearCode (ZMod 2) (Fin 3)) ≤ hammingNorm e₀ :=
      Nat.sInf_le ⟨e₀, ⟨Submodule.mem_top, he₀_not⟩, rfl⟩
    have hwt : hammingNorm e₀ = 1 := by decide
    omega
  · rw [Nat.succ_le_iff, lt_cssDistX_iff hdim]
    intro c _ hcZ
    have hc_ne : c ≠ 0 := fun h0 ↦ hcZ (h0 ▸ Submodule.zero_mem _)
    exact hammingNorm_pos_iff.mpr hc_ne

/-- The $Z$-distance of $(\top, \mathrm{singleParityCheckCode}\ (\mathrm{ZMod}\ 2)\
(\mathrm{Fin}\ 3))$ is $2$. -/
theorem cssDistZ_top_singleParityCheck_fin_three_zmod_two :
    cssDistZ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) = 2 := by
  have hcss := isCSSCode_top_singleParityCheck_fin_three_zmod_two
  have hdim : 0 < cssLogicalDim (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
        TauCeti.LinearCode (ZMod 2) (Fin 3)) := by
    rw [cssLogicalDim_top_singleParityCheck_fin_three_zmod_two]; decide
  apply le_antisymm
  · let v : Fin 3 → ZMod 2 := ![1, 1, 0]
    have hv_mem : v ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) := by
      rw [TauCeti.mem_singleParityCheckCode]
      decide
    have hv_not : v ∉ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)).euclideanDual := by
      rw [Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot]
      decide
    have hle : cssDistZ (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3))
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
          TauCeti.LinearCode (ZMod 2) (Fin 3)) ≤ hammingNorm v :=
      Nat.sInf_le ⟨v, ⟨hv_mem, hv_not⟩, rfl⟩
    have hwt : hammingNorm v = 2 := by decide
    omega
  · rw [Nat.succ_le_iff, hcss.lt_cssDistZ_iff hdim]
    intro c hcZ hcX
    rw [TauCeti.mem_singleParityCheckCode] at hcZ
    rw [Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at hcX
    revert c
    decide +revert

end QuantumCSSCodes

end Papers.arxiv_2603_08941
