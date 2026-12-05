module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Pantazis, Michelle Chong,
   "Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
   Distribution Networks", arXiv:2608.11141, https://arxiv.org/abs/2608.11141. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11141.ControllerSynthesis

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sparse Inverter Placement and Multi-Feeder Radial Networks

This module formalizes the sparse inverter topology extension and multi-feeder radial network
synthesis framework from Pantazis and Chong, *Certificate-based Synthesis of Coordinated Droop
Control for Heterogeneous Radial Distribution Networks* (`arXiv:2608.11141`), in Lean with standard
axioms.

When only a subset $\mathcal{I} = \{\iota_1, \dots, \iota_m\} \subseteq \mathcal{N}$ of the $N$
monitored buses is equipped with controllable inverters, the selection matrix
$S_{\mathcal{I}} \in \{0, 1\}^{m \times N}$ produces two sensitivity matrices:
$H_{\mathcal{N}\mathcal{I}} := H S_{\mathcal{I}}^\top \in \mathbb{R}^{N \times m}$ governing
all-bus voltage certification and $H_{\mathcal{I}\mathcal{I}} := S_{\mathcal{I}} H
S_{\mathcal{I}}^\top \in \mathbb{R}^{m \times m}$ governing closed-loop droop feedback shaping.
The sparse synthesis linear program simultaneously designs a communication-sparse virtual
controller at the $m$ inverter buses and certifies all $N$ monitored bus voltages—including
unactuated buses outside $\mathcal{I}$. For multi-feeder radial distribution networks exiting a
common substation root bus, the aggregate sensitivity matrix $H$ is block diagonal over the feeders
while communication is restricted to intra-feeder links.

## Main declarations

* `Papers.arxiv_2608_11141.selectionMatrix`,
  `Papers.arxiv_2608_11141.selectionMatrix_mulVec`,
  `Papers.arxiv_2608_11141.transpose_selectionMatrix_mulVec_apply_of_mem`,
  `Papers.arxiv_2608_11141.transpose_selectionMatrix_mulVec_apply_of_notMem`,
  `Papers.arxiv_2608_11141.selectionMatrix_mul_transpose`,
  `Papers.arxiv_2608_11141.selectionMatrix_mulVec_ones`:
  row-selection matrix $S_{\mathcal{I}} \in \{0,1\}^{m \times N}$ associated with an inverter
  embedding $\iota : \mathrm{Fin}\ m \hookrightarrow \mathrm{Fin}\ N$, coordinate extraction
  $x_{\mathcal{I}} = S_{\mathcal{I}} x$, zero-padded injection embedding
  $q_g = S_{\mathcal{I}}^\top q_{\mathcal{I}}$, and right-invertibility
  $S_{\mathcal{I}} S_{\mathcal{I}}^\top = I_m$.
* `Papers.arxiv_2608_11141.sparseFullSensitivity`,
  `Papers.arxiv_2608_11141.sparseActuatedSensitivity`,
  `Papers.arxiv_2608_11141.negDef_sparseActuatedSensitivity`,
  `Papers.arxiv_2608_11141.voltageOutput_transpose_selectionMatrix_mulVec`,
  `Papers.arxiv_2608_11141.selectionMatrix_mulVec_voltageOutput`,
  `Papers.arxiv_2608_11141.not_surjective_sparseFullSensitivity_of_lt`:
  rectangular sensitivity $H_{\mathcal{N}\mathcal{I}} = H S_{\mathcal{I}}^\top$, square actuated
  submatrix $H_{\mathcal{I}\mathcal{I}} = S_{\mathcal{I}} H S_{\mathcal{I}}^\top$, negative
  definiteness and invertibility of $H_{\mathcal{I}\mathcal{I}}$ when $-H$ is positive definite,
  exact sparse and normalized output identities, and non-surjectivity of
  $H_{\mathcal{N}\mathcal{I}}$ whenever $m < N$.
* `Papers.arxiv_2608_11141.IsSparseSynthesisLPFeasible`,
  `Papers.arxiv_2608_11141.convex_isSparseSynthesisLPFeasible`,
  `Papers.arxiv_2608_11141.sparseSynthesisLPObjective`,
  `Papers.arxiv_2608_11141.isSparseSynthesisLPFeasible_refl_iff`,
  `Papers.arxiv_2608_11141.sparse_synthesis_certificates_of_bounds`,
  `Papers.arxiv_2608_11141.sparse_synthesis_certificates`,
  `Papers.arxiv_2608_11141.exists_isSparseSynthesisLPFeasible_diagonal_mask`:
  sparse joint synthesis LP feasibility and objective, exact full-actuation equivalence with
  `IsJointSynthesisLPFeasible`, all-bus safety and voltage certificates (including unactuated
  buses), and constructive diagonal-mask feasibility when $-H$ is positive definite.
* `Papers.arxiv_2608_11141.multiFeederSensitivity`,
  `Papers.arxiv_2608_11141.negDef_multiFeederSensitivity`,
  `Papers.arxiv_2608_11141.sameFeederMask`,
  `Papers.arxiv_2608_11141.simbenchFeederLen`,
  `Papers.arxiv_2608_11141.simbenchInitialInverters`,
  `Papers.arxiv_2608_11141.simbenchAugmentedInverters`,
  `Papers.arxiv_2608_11141.exists_simbench_sparse_nonvacuous`:
  multi-feeder block-diagonal sensitivity matrix $H = \mathrm{blkdiag}(H_{F_1}, \dots, H_{F_K})$,
  intra-feeder communication mask, 26-bus four-feeder rural network topology with initial
  8-inverter and augmented 10-inverter placements, and a constructive all-bus safety certificate
  witness on the 26-bus sparse topology.

## Source correspondence

Corresponds to `arXiv:2608.11141` (`autosam.tex`):
* Section 5.3: `selectionMatrix`, `sparseFullSensitivity`, `sparseActuatedSensitivity`,
  `negDef_sparseActuatedSensitivity`, `voltageOutput_transpose_selectionMatrix_mulVec`,
  `selectionMatrix_mulVec_voltageOutput`, `voltageOutput_sparse_virtualCommand_normalized`,
  `not_surjective_sparseFullSensitivity_of_lt`, `IsSparseSynthesisLPFeasible`,
  `isSparseSynthesisLPFeasible_refl_iff`, `sparse_synthesis_certificates_of_bounds`,
  `sparse_synthesis_certificates`.
* Section 6.2:
  `multiFeederSensitivity`, `negDef_multiFeederSensitivity`, `sameFeederMask`,
  `simbenchFeederLen`, `simbenchInitialInverters`, `simbenchAugmentedInverters`,
  `exists_simbench_sparse_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_11141

/-! ### 1. Selection matrices, sparse sensitivity submatrices, and output dynamics -/

section SparseTopology

/-- Selection matrix $S_{\mathcal{I}} \in \{0, 1\}^{m \times N}$ associated with an injective
inverter-bus placement $\iota : \mathrm{Fin}\ m \hookrightarrow \mathrm{Fin}\ N$, satisfying
$(S_{\mathcal{I}})_{a,i} = 1$ if $i = \iota(a)$ and $0$ otherwise. -/
noncomputable def selectionMatrix {m N : ℕ} (ι : Fin m ↪ Fin N) : Matrix (Fin m) (Fin N) ℝ :=
  fun a i ↦ if i = ι a then 1 else 0

/-- Definitional unfolding of `selectionMatrix`. -/
theorem selectionMatrix_def {m N : ℕ} (ι : Fin m ↪ Fin N) :
    selectionMatrix ι = fun a i ↦ if i = ι a then 1 else 0 := rfl

/-- Entrywise evaluation of `selectionMatrix`. -/
@[simp, grind =] theorem selectionMatrix_apply {m N : ℕ} (ι : Fin m ↪ Fin N) (a : Fin m)
    (i : Fin N) : selectionMatrix ι a i = if i = ι a then 1 else 0 := rfl

/-- Zero-one entries $S_{\mathcal{I}, a, i} \in \{0, 1\}$ of `selectionMatrix`. -/
theorem selectionMatrix_mem_zero_one {m N : ℕ} (ι : Fin m ↪ Fin N) (a : Fin m) (i : Fin N) :
    selectionMatrix ι a i = 0 ∨ selectionMatrix ι a i = 1 := by
  rw [selectionMatrix_apply]; split_ifs <;> simp

/-- Componentwise restriction identity $(S_{\mathcal{I}} x)_a = x_{\iota(a)}$. -/
theorem selectionMatrix_mulVec_apply {m N : ℕ} (ι : Fin m ↪ Fin N) (x : Fin N → ℝ) (a : Fin m) :
    (selectionMatrix ι *ᵥ x) a = x (ι a) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single (ι a) (fun i _ hi ↦ ?_) fun hi ↦
    absurd (Finset.mem_univ _) hi).trans (by simp)
  simp [selectionMatrix_apply, hi]

/-- Vector restriction identity $S_{\mathcal{I}} x = x \circ \iota$ extracting components at
inverter buses. -/
@[simp] theorem selectionMatrix_mulVec {m N : ℕ} (ι : Fin m ↪ Fin N) (x : Fin N → ℝ) :
    selectionMatrix ι *ᵥ x = x ∘ ι := by ext a; exact selectionMatrix_mulVec_apply ι x a

/-- Componentwise embedding identity $(S_{\mathcal{I}}^\top q_{\mathcal{I}})_{\iota(a)} =
q_{\mathcal{I}, a}$ at actuated inverter buses. -/
@[simp] theorem transpose_selectionMatrix_mulVec_apply_of_mem {m N : ℕ} (ι : Fin m ↪ Fin N)
    (q_I : Fin m → ℝ) (a : Fin m) : ((selectionMatrix ι)ᵀ *ᵥ q_I) (ι a) = q_I a := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single a (fun b _ hb ↦ ?_) fun ha ↦
    absurd (Finset.mem_univ _) ha).trans (by simp)
  have hne : ι a ≠ ι b := fun h ↦ hb (ι.injective h).symm
  simp [Matrix.transpose_apply, selectionMatrix_apply, hne]

/-- Zero reactive-power injection $(S_{\mathcal{I}}^\top q_{\mathcal{I}})_i = 0$ at every
unactuated bus $i \notin \mathrm{range}(\iota)$. -/
theorem transpose_selectionMatrix_mulVec_apply_of_notMem {m N : ℕ} (ι : Fin m ↪ Fin N)
    (q_I : Fin m → ℝ) {i : Fin N} (hi : i ∉ Set.range ι) :
    ((selectionMatrix ι)ᵀ *ᵥ q_I) i = 0 := by
  rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hne : i ≠ ι b := fun h ↦ hi ⟨b, h.symm⟩
  simp [Matrix.transpose_apply, selectionMatrix_apply, hne]

/-- Exact coordinatewise characterization of the zero-padded reactive-power embedding
$q_g = S_{\mathcal{I}}^\top q_{\mathcal{I}}$. -/
theorem transpose_selectionMatrix_mulVec_apply {m N : ℕ} (ι : Fin m ↪ Fin N) (q_I : Fin m → ℝ)
    (i : Fin N) [Decidable (∃ a : Fin m, ι a = i)] :
    ((selectionMatrix ι)ᵀ *ᵥ q_I) i = if h : ∃ a : Fin m, ι a = i then q_I h.choose else 0 := by
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    exact transpose_selectionMatrix_mulVec_apply_of_mem ι q_I h.choose
  · exact transpose_selectionMatrix_mulVec_apply_of_notMem ι q_I (by simpa using h)

/-- Magnitude bound $|(S_{\mathcal{I}}^\top q_{\mathcal{I}})_i| \le Q_a^{\max}$ at actuated
buses $\iota(a)$ and $0$ at unactuated buses whenever $|q_{\mathcal{I}, a}| \le Q_a^{\max}$. -/
theorem abs_transpose_selectionMatrix_mulVec_le {m N : ℕ} (ι : Fin m ↪ Fin N)
    {q_I QMax : Fin m → ℝ} (hq : ∀ a : Fin m, |q_I a| ≤ QMax a) (i : Fin N)
    [Decidable (∃ a : Fin m, ι a = i)] :
    |((selectionMatrix ι)ᵀ *ᵥ q_I) i| ≤
      if h : ∃ a : Fin m, ι a = i then QMax h.choose else 0 := by
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    rw [transpose_selectionMatrix_mulVec_apply_of_mem]; exact hq h.choose
  · rw [transpose_selectionMatrix_mulVec_apply_of_notMem ι q_I (by simpa using h), abs_zero]

/-- Right-invertibility $S_{\mathcal{I}} S_{\mathcal{I}}^\top = I_m$ of `selectionMatrix` for
any injective placement $\iota$. -/
@[simp] theorem selectionMatrix_mul_transpose {m N : ℕ} (ι : Fin m ↪ Fin N) :
    selectionMatrix ι * (selectionMatrix ι)ᵀ = 1 := by
  ext a b; rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab; rw [Matrix.one_apply_eq]
    refine (Finset.sum_eq_single (ι a) (fun i _ hi ↦ ?_) fun hi ↦
      absurd (Finset.mem_univ _) hi).trans (by simp)
    simp [selectionMatrix_apply, hi]
  · rw [Matrix.one_apply_ne hab]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i = ι a
    · have hib : i ≠ ι b := fun h ↦ hab (ι.injective (hia.symm.trans h))
      simp [Matrix.transpose_apply, selectionMatrix_apply, hib]
    · simp [selectionMatrix_apply, hia]

/-- Preservation of the all-ones vector under selection: $S_{\mathcal{I}} \mathbf{1}_N =
\mathbf{1}_m$. -/
theorem selectionMatrix_mulVec_ones {m N : ℕ} (ι : Fin m ↪ Fin N) :
    selectionMatrix ι *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = fun _ : Fin m ↦ 1 := by ext a; simp

/-- Full-bus sparse sensitivity matrix $H_{\mathcal{N}\mathcal{I}} := H S_{\mathcal{I}}^\top \in
\mathbb{R}^{N \times m}$ mapping inverter reactive injections $q_{\mathcal{I}}$ to all $N$
monitored bus voltages. -/
noncomputable def sparseFullSensitivity {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) : Matrix (Fin N) (Fin m) ℝ := H * (selectionMatrix ι)ᵀ

/-- Definitional unfolding of `sparseFullSensitivity`. -/
theorem sparseFullSensitivity_def {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (ι : Fin m ↪ Fin N) :
    sparseFullSensitivity H ι = H * (selectionMatrix ι)ᵀ := rfl

/-- Column-selection formula $(H_{\mathcal{N}\mathcal{I}})_{i, a} = H_{i, \iota(a)}$. -/
@[simp, grind =] theorem sparseFullSensitivity_apply {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) (i : Fin N) (a : Fin m) :
    sparseFullSensitivity H ι i a = H i (ι a) := by
  rw [sparseFullSensitivity_def, Matrix.mul_apply]
  refine (Finset.sum_eq_single (ι a) (fun j _ hj ↦ ?_) fun hj ↦
    absurd (Finset.mem_univ _) hj).trans (by simp)
  simp [Matrix.transpose_apply, selectionMatrix_apply, hj]

/-- Actuated-bus sensitivity matrix $H_{\mathcal{I}\mathcal{I}} := S_{\mathcal{I}} H
S_{\mathcal{I}}^\top \in \mathbb{R}^{m \times m}$ appearing in local feedback shaping at
inverter buses. -/
noncomputable def sparseActuatedSensitivity {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) : Matrix (Fin m) (Fin m) ℝ :=
  selectionMatrix ι * H * (selectionMatrix ι)ᵀ

/-- Definitional unfolding of `sparseActuatedSensitivity`. -/
theorem sparseActuatedSensitivity_def {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) :
    sparseActuatedSensitivity H ι = selectionMatrix ι * H * (selectionMatrix ι)ᵀ := rfl

/-- Principal-submatrix evaluation $(H_{\mathcal{I}\mathcal{I}})_{a, b} = H_{\iota(a), \iota(b)}$.
-/
@[simp, grind =] theorem sparseActuatedSensitivity_apply {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) (a b : Fin m) :
    sparseActuatedSensitivity H ι a b = H (ι a) (ι b) := by
  rw [sparseActuatedSensitivity_def, Matrix.mul_assoc, ← sparseFullSensitivity_def,
    Matrix.mul_apply]
  refine (Finset.sum_eq_single (ι a) (fun i _ hi ↦ ?_) fun hi ↦
    absurd (Finset.mem_univ _) hi).trans (by simp)
  simp [selectionMatrix_apply, hi]

/-- Exact submatrix identity $S_{\mathcal{I}} H S_{\mathcal{I}}^\top =
H.\mathrm{submatrix}\ \iota\ \iota$. -/
theorem sparseActuatedSensitivity_eq_submatrix {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) : sparseActuatedSensitivity H ι = H.submatrix ι ι := by
  ext a b; rw [sparseActuatedSensitivity_apply, Matrix.submatrix_apply]

/-- Row-selection relation $S_{\mathcal{I}} H_{\mathcal{N}\mathcal{I}} =
H_{\mathcal{I}\mathcal{I}}$. -/
@[simp] theorem selectionMatrix_mul_sparseFullSensitivity {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) :
    selectionMatrix ι * sparseFullSensitivity H ι = sparseActuatedSensitivity H ι := by
  rw [sparseFullSensitivity_def, sparseActuatedSensitivity_def, Matrix.mul_assoc]

/-- Exact full-actuation identity $S_{\mathcal{I}} = I_N$ when $\iota = \mathrm{refl}$. -/
@[simp] theorem selectionMatrix_refl (N : ℕ) :
    selectionMatrix (Function.Embedding.refl (Fin N)) = 1 := by
  ext i j; simp [selectionMatrix_apply, Matrix.one_apply, eq_comm]

/-- Full-actuation reduction $H_{\mathcal{N}\mathcal{I}} = H$ when $\iota = \mathrm{refl}$. -/
@[simp] theorem sparseFullSensitivity_refl {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    sparseFullSensitivity H (Function.Embedding.refl (Fin N)) = H := by ext i j; simp

/-- Full-actuation reduction $H_{\mathcal{I}\mathcal{I}} = H$ when $\iota = \mathrm{refl}$. -/
@[simp] theorem sparseActuatedSensitivity_refl {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    sparseActuatedSensitivity H (Function.Embedding.refl (Fin N)) = H := by ext i j; simp

/-- Symmetry inheritance: if $H$ is symmetric, then $H_{\mathcal{I}\mathcal{I}}$ is symmetric. -/
theorem sparseActuatedSensitivity_isSymm {m N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsSymm) (ι : Fin m ↪ Fin N) : (sparseActuatedSensitivity H ι).IsSymm := by
  rw [sparseActuatedSensitivity_eq_submatrix]
  ext a b; simpa [Matrix.transpose_apply] using (congrFun (congrFun hH (ι b)) (ι a)).symm

/-- Negative definiteness inheritance: whenever $-H$ is positive definite and $\iota$ is an
injective placement, $-H_{\mathcal{I}\mathcal{I}}$ is positive definite. -/
theorem negDef_sparseActuatedSensitivity {m N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : (-H).PosDef) (ι : Fin m ↪ Fin N) : (-sparseActuatedSensitivity H ι).PosDef := by
  have hsub : -sparseActuatedSensitivity H ι = (-H).submatrix ι ι := by
    ext a b; simp [Matrix.neg_apply, sparseActuatedSensitivity_apply]
  rw [hsub]; exact hH.submatrix ι.injective

/-- Strict negativity $(H_{\mathcal{I}\mathcal{I}})_{aa} < 0$ of every actuated diagonal
sensitivity entry whenever $-H$ is positive definite. -/
theorem sparseActuatedSensitivity_diag_neg_of_posDef {m N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : (-H).PosDef) (ι : Fin m ↪ Fin N) (a : Fin m) :
    sparseActuatedSensitivity H ι a a < 0 := by
  have hv : (Pi.single a (1 : ℝ) : Fin m → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h a
  have hpos := (negDef_sparseActuatedSensitivity hH ι).dotProduct_mulVec_pos hv
  have hdot :
      star (Pi.single a (1 : ℝ)) ⬝ᵥ ((-sparseActuatedSensitivity H ι) *ᵥ Pi.single a (1 : ℝ)) =
        -sparseActuatedSensitivity H ι a a := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hdot] at hpos; linarith

/-- Invertibility (`IsUnit`) of $H_{\mathcal{I}\mathcal{I}}$ whenever $-H$ is positive definite.
-/
theorem isUnit_sparseActuatedSensitivity {m N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : (-H).PosDef) (ι : Fin m ↪ Fin N) : IsUnit (sparseActuatedSensitivity H ι) := by
  simpa using (negDef_sparseActuatedSensitivity hH ι).isUnit.neg

/-- Nonzero determinant $\det(H_{\mathcal{I}\mathcal{I}}) \ne 0$ whenever $-H$ is positive
definite. -/
theorem det_sparseActuatedSensitivity_ne_zero {m N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : (-H).PosDef) (ι : Fin m ↪ Fin N) : (sparseActuatedSensitivity H ι).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sparseActuatedSensitivity hH ι)).ne_zero

/-- Full-bus voltage output identity
$y_{\mathcal{N}} = H_{\mathcal{N}\mathcal{I}} q_{\mathcal{I}} + \phi_{\mathcal{N}} + y_0
\mathbf{1}_N$ under zero-padded sparse inverter injections $q_g = S_{\mathcal{I}}^\top
q_{\mathcal{I}}$. -/
theorem voltageOutput_transpose_selectionMatrix_mulVec {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) (q_I : Fin m → ℝ) (φ : Fin N → ℝ) (y₀ : ℝ) :
    voltageOutput H ((selectionMatrix ι)ᵀ *ᵥ q_I) φ y₀ =
      sparseFullSensitivity H ι *ᵥ q_I + φ + fun _ ↦ y₀ := by
  rw [voltageOutput_def, Matrix.mulVec_mulVec, ← sparseFullSensitivity_def]

/-- Actuated-bus voltage feedback identity
$S_{\mathcal{I}} y_{\mathcal{N}} = H_{\mathcal{I}\mathcal{I}} q_{\mathcal{I}} +
S_{\mathcal{I}} \phi_{\mathcal{N}} + y_0 \mathbf{1}_m$. -/
theorem selectionMatrix_mulVec_voltageOutput {m N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (ι : Fin m ↪ Fin N) (q_I : Fin m → ℝ) (φ : Fin N → ℝ) (y₀ : ℝ) :
    selectionMatrix ι *ᵥ voltageOutput H ((selectionMatrix ι)ᵀ *ᵥ q_I) φ y₀ =
      voltageOutput (sparseActuatedSensitivity H ι) q_I (selectionMatrix ι *ᵥ φ) y₀ := by
  rw [voltageOutput_transpose_selectionMatrix_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, selectionMatrix_mul_sparseFullSensitivity, voltageOutput_def]
  congr 1; ext a; simp [selectionMatrix_mulVec_apply]

/-- Componentwise evaluation of the normalized sparse voltage output representation
$y_{\mathcal{N}}(t) = H_{\mathcal{N}\mathcal{I}} U \xi(t) + H_{\mathcal{N}\mathcal{I}}
(q_\phi + y_0(t) q_y) + \phi_{\mathcal{N}}(t) + y_0(t) \mathbf{1}_N$ along any virtual inverter
state trajectory $z_{\mathcal{I}}(t) \in \mathcal{Z}(r_z)$, with normalized state
$\xi_b(t) = z_{\mathcal{I}, b}(t) / r_{z, b}$ satisfying $|\xi_b(t)| \le 1$. -/
theorem voltageOutput_sparse_virtualCommand_normalized {m N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (ι : Fin m ↪ Fin N)
    {G_I U : Matrix (Fin m) (Fin m) ℝ} {r_z qPhi qY : Fin m → ℝ}
    {z_I : ℝ → Fin m → ℝ} {φ : ℝ → Fin N → ℝ} {y₀ : ℝ → ℝ}
    (hr : IsPosRadii r_z) (hU : U = scaledCoordMatrix G_I r_z)
    {t : ℝ} (hz : z_I t ∈ stateBox r_z) :
    let q_I := virtualCommand G_I z_I (affineFeedforward qPhi qY y₀)
    let ξ := normalizedVirtualState (z_I t) r_z
    voltageOutput H ((selectionMatrix ι)ᵀ *ᵥ q_I t) (φ t) (y₀ t) =
        (sparseFullSensitivity H ι * U) *ᵥ ξ +
          sparseFullSensitivity H ι *ᵥ (qPhi + y₀ t • qY) + φ t + (fun _ ↦ y₀ t) ∧
      ∀ b : Fin m, |ξ b| ≤ 1 := by
  refine ⟨?_, abs_normalizedVirtualState_le_one hr hz⟩
  have hGz := mulVec_eq_scaledCoordMatrix_mulVec_normalizedVirtualState hr hU (z_I t)
  rw [voltageOutput_transpose_selectionMatrix_mulVec, virtualCommand_eq, affineFeedforward_eq,
    Matrix.mulVec_add, hGz, Matrix.mulVec_mulVec]

/-- Linear-map obstruction for strictly sparse placement ($m < N$): the rectangular map
`fun q_I ↦ sparseFullSensitivity H ι *ᵥ q_I : (Fin m → ℝ) → (Fin N → ℝ)` is not surjective, so
arbitrary exogenous disturbances $\delta \in \mathbb{R}^N$ cannot in general be cancelled
identically by choosing $\tilde q \in \mathbb{R}^m$ with
$H_{\mathcal{N}\mathcal{I}} \tilde q = -\delta$. -/
theorem not_surjective_sparseFullSensitivity_of_lt {m N : ℕ} (hlt : m < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (ι : Fin m ↪ Fin N) :
    ¬Function.Surjective (fun q_I : Fin m → ℝ ↦ sparseFullSensitivity H ι *ᵥ q_I) := by
  intro hSurj
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin (sparseFullSensitivity H ι)
  have hLe := LinearMap.finrank_range_le T
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hLe; omega

/-- Concrete disturbance non-cancellation corollary when $m < N$: for every $H$ and $\iota$, there
exists a disturbance $\delta \in \mathbb{R}^N$ admitting no feedforward vector
$\tilde q \in \mathbb{R}^m$ such that $H_{\mathcal{N}\mathcal{I}} \tilde q + \delta = 0$. -/
theorem exists_uneliminable_disturbance_of_lt {m N : ℕ} (hlt : m < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (ι : Fin m ↪ Fin N) :
    ∃ δ : Fin N → ℝ, ∀ qTilde : Fin m → ℝ, sparseFullSensitivity H ι *ᵥ qTilde + δ ≠ 0 := by
  obtain ⟨y, hy⟩ :
      ∃ y : Fin N → ℝ, ¬∃ qTilde : Fin m → ℝ, sparseFullSensitivity H ι *ᵥ qTilde = y := by
    simpa [Function.Surjective] using not_surjective_sparseFullSensitivity_of_lt hlt H ι
  exact ⟨-y, fun qTilde hZero ↦ hy ⟨qTilde, by simpa using eq_neg_of_add_eq_zero_left hZero⟩⟩

end SparseTopology

/-! ### 2. Sparse controller synthesis linear program and all-bus safety certificates -/

section SparseSynthesisLP

/-- Feasibility predicate for the sparse joint controller and heterogeneous voltage-certificate
synthesis linear program over decision variables $(U, V, A, \mu, b, r_z, q_\phi, q_y)$ with
$m \le N$ controllable inverters placed along
$\iota : \mathrm{Fin}\ m \hookrightarrow \mathrm{Fin}\ N$.
Voltage-envelope and four-vertex residual constraints use $H_{\mathcal{N}\mathcal{I}}$ over all
$N$ monitored buses, while diagonal feedback shaping uses $H_{\mathcal{I}\mathcal{I}}$ and
inward-pointing droop constraints enforce $d_a b_{\iota(a)} \le r_{z, a}$ at inverter buses. -/
def IsSparseSynthesisLPFeasible {m N : ℕ} (ι : Fin m ↪ Fin N) (M : Set (Fin m × Fin m))
    (H : Matrix (Fin N) (Fin N) ℝ) (d_I z₀ : Fin m → ℝ) (φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ)
    (rLo QMax αLo αHi : Fin m → ℝ) (U V : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (μ b : Fin N → ℝ) (r_z qPhi qY : Fin m → ℝ) : Prop :=
  (∀ a c : Fin m, (a, c) ∉ M → U a c = 0) ∧
  (∀ i : Fin N, ∀ c : Fin m,
    0 ≤ A i c ∧ -A i c ≤ (sparseFullSensitivity H ι * U) i c ∧
      (sparseFullSensitivity H ι * U) i c ≤ A i c) ∧
  (∀ a c : Fin m, 0 ≤ V a c ∧ -V a c ≤ U a c ∧ U a c ≤ V a c) ∧
  (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
    -μ i + φBar i ≤ y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ∧
      y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i) ∧
  (∀ i : Fin N, (∑ c : Fin m, A i c) + μ i ≤ b i) ∧
  (∀ a : Fin m, |z₀ a| ≤ r_z a ∧ d_I a * b (ι a) ≤ r_z a ∧ rLo a ≤ r_z a) ∧
  (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ a : Fin m,
    -QMax a + (∑ c : Fin m, V a c) ≤ qPhi a + y₀' * qY a ∧
      qPhi a + y₀' * qY a ≤ QMax a - (∑ c : Fin m, V a c)) ∧
  (∀ a : Fin m,
    -αHi a * r_z a ≤ (sparseActuatedSensitivity H ι * U) a a ∧
      (sparseActuatedSensitivity H ι * U) a a ≤ -αLo a * r_z a) ∧
  (∀ i : Fin N, 0 ≤ μ i ∧ 0 ≤ b i) ∧ (∀ a : Fin m, 0 ≤ r_z a)

/-- Definitional unfolding of `IsSparseSynthesisLPFeasible`. -/
theorem isSparseSynthesisLPFeasible_def {m N : ℕ} (ι : Fin m ↪ Fin N) (M : Set (Fin m × Fin m))
    (H : Matrix (Fin N) (Fin N) ℝ) (d_I z₀ : Fin m → ℝ) (φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ)
    (rLo QMax αLo αHi : Fin m → ℝ) (U V : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (μ b : Fin N → ℝ) (r_z qPhi qY : Fin m → ℝ) :
    IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi
        qY =
      ((∀ a c : Fin m, (a, c) ∉ M → U a c = 0) ∧
      (∀ i c, 0 ≤ A i c ∧ -A i c ≤ (sparseFullSensitivity H ι * U) i c ∧
        (sparseFullSensitivity H ι * U) i c ≤ A i c) ∧
      (∀ a c : Fin m, 0 ≤ V a c ∧ -V a c ≤ U a c ∧ U a c ≤ V a c) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
        -μ i + φBar i ≤ y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ∧
          y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i) ∧
      (∀ i : Fin N, (∑ c : Fin m, A i c) + μ i ≤ b i) ∧
      (∀ a : Fin m, |z₀ a| ≤ r_z a ∧ d_I a * b (ι a) ≤ r_z a ∧ rLo a ≤ r_z a) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ a : Fin m,
        -QMax a + (∑ c : Fin m, V a c) ≤ qPhi a + y₀' * qY a ∧
          qPhi a + y₀' * qY a ≤ QMax a - (∑ c : Fin m, V a c)) ∧
      (∀ a : Fin m, -αHi a * r_z a ≤ (sparseActuatedSensitivity H ι * U) a a ∧
        (sparseActuatedSensitivity H ι * U) a a ≤ -αLo a * r_z a) ∧
      (∀ i : Fin N, 0 ≤ μ i ∧ 0 ≤ b i) ∧ (∀ a : Fin m, 0 ≤ r_z a)) := rfl

/-- Logical characterization of `IsSparseSynthesisLPFeasible`. -/
@[simp, grind =] theorem isSparseSynthesisLPFeasible_iff {m N : ℕ} {ι : Fin m ↪ Fin N}
    {M : Set (Fin m × Fin m)} {H : Matrix (Fin N) (Fin N) ℝ} {d_I z₀ : Fin m → ℝ}
    {φBar : Fin N → ℝ} {y₀Lo y₀Hi : ℝ} {rLo QMax αLo αHi : Fin m → ℝ}
    {U V : Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin N) (Fin m) ℝ}
    {μ b : Fin N → ℝ} {r_z qPhi qY : Fin m → ℝ} :
    IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi
        qY ↔
      (∀ a c : Fin m, (a, c) ∉ M → U a c = 0) ∧
      (∀ i c, 0 ≤ A i c ∧ -A i c ≤ (sparseFullSensitivity H ι * U) i c ∧
        (sparseFullSensitivity H ι * U) i c ≤ A i c) ∧
      (∀ a c : Fin m, 0 ≤ V a c ∧ -V a c ≤ U a c ∧ U a c ≤ V a c) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ i : Fin N,
        -μ i + φBar i ≤ y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ∧
          y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i) ∧
      (∀ i : Fin N, (∑ c : Fin m, A i c) + μ i ≤ b i) ∧
      (∀ a : Fin m, |z₀ a| ≤ r_z a ∧ d_I a * b (ι a) ≤ r_z a ∧ rLo a ≤ r_z a) ∧
      (∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ), ∀ a : Fin m,
        -QMax a + (∑ c : Fin m, V a c) ≤ qPhi a + y₀' * qY a ∧
          qPhi a + y₀' * qY a ≤ QMax a - (∑ c : Fin m, V a c)) ∧
      (∀ a : Fin m, -αHi a * r_z a ≤ (sparseActuatedSensitivity H ι * U) a a ∧
        (sparseActuatedSensitivity H ι * U) a a ≤ -αLo a * r_z a) ∧
      (∀ i : Fin N, 0 ≤ μ i ∧ 0 ≤ b i) ∧ (∀ a : Fin m, 0 ≤ r_z a) := Iff.rfl

section SparseLPProjections

variable {m N : ℕ} {ι : Fin m ↪ Fin N} {M : Set (Fin m × Fin m)}
  {H : Matrix (Fin N) (Fin N) ℝ} {d_I z₀ : Fin m → ℝ} {φBar : Fin N → ℝ} {y₀Lo y₀Hi : ℝ}
  {rLo QMax αLo αHi : Fin m → ℝ} {U V : Matrix (Fin m) (Fin m) ℝ}
  {A : Matrix (Fin N) (Fin m) ℝ} {μ b : Fin N → ℝ} {r_z qPhi qY : Fin m → ℝ}

/-- Communication-mask sparsity $U_{ac} = 0$ for $(a, c) \notin \mathcal{M}$. -/
theorem IsSparseSynthesisLPFeasible.sparse_U (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo
    y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) {a c : Fin m} (hac : (a, c) ∉ M) :
    U a c = 0 := h.1 a c hac

/-- Entrywise nonnegativity $A_{ic} \ge 0$ of the all-bus sensitivity envelope. -/
theorem IsSparseSynthesisLPFeasible.A_nonneg (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo
    y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (i : Fin N) (c : Fin m) :
    0 ≤ A i c := (h.2.1 i c).1

/-- Scaled all-bus voltage sensitivity envelope
$-A_{ic} \le (H_{\mathcal{N}\mathcal{I}} U)_{ic} \le A_{ic}$. -/
theorem IsSparseSynthesisLPFeasible.W_full_bounds (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (i : Fin N) (c : Fin m) :
    -A i c ≤ (sparseFullSensitivity H ι * U) i c ∧
      (sparseFullSensitivity H ι * U) i c ≤ A i c := (h.2.1 i c).2

/-- Entrywise magnitude bound $|(H_{\mathcal{N}\mathcal{I}} U)_{ic}| \le A_{ic}$. -/
theorem IsSparseSynthesisLPFeasible.abs_W_full_le (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (i : Fin N) (c : Fin m) :
    |(sparseFullSensitivity H ι * U) i c| ≤ A i c := abs_le.mpr (h.W_full_bounds i c)

/-- Induced actuated-bus scaled sensitivity envelope
$-A_{\iota(a), c} \le (H_{\mathcal{I}\mathcal{I}} U)_{a, c} \le A_{\iota(a), c}$. -/
theorem IsSparseSynthesisLPFeasible.W_act_bounds (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a c : Fin m) :
    -A (ι a) c ≤ (sparseActuatedSensitivity H ι * U) a c ∧
      (sparseActuatedSensitivity H ι * U) a c ≤ A (ι a) c := by
  have hmul :
      (sparseActuatedSensitivity H ι * U) a c = (sparseFullSensitivity H ι * U) (ι a) c := by
    rw [← selectionMatrix_mul_sparseFullSensitivity, Matrix.mul_assoc, Matrix.mul_apply]
    refine (Finset.sum_eq_single (ι a) (fun i _ hi ↦ ?_) fun hi ↦
      absurd (Finset.mem_univ _) hi).trans (by simp)
    simp [selectionMatrix_apply, hi]
  rw [hmul]; exact h.W_full_bounds (ι a) c

/-- Entrywise nonnegativity $V_{ac} \ge 0$ of the control-reserve envelope. -/
theorem IsSparseSynthesisLPFeasible.V_nonneg (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo
    y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a c : Fin m) : 0 ≤ V a c := (h.2.2.1 a c).1

/-- Scaled controller envelope $-V_{ac} \le U_{ac} \le V_{ac}$. -/
theorem IsSparseSynthesisLPFeasible.U_bounds (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo
    y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a c : Fin m) :
    -V a c ≤ U a c ∧ U a c ≤ V a c := (h.2.2.1 a c).2

/-- Two-vertex residual inequalities over all $N$ monitored buses from
`IsSparseSynthesisLPFeasible`. -/
theorem IsSparseSynthesisLPFeasible.residual_vertex_bounds (h : IsSparseSynthesisLPFeasible ι M H
    d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (i : Fin N) :
    -μ i + φBar i ≤ y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ∧
      y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i ≤ μ i - φBar i :=
  h.2.2.2.1 y₀' hy₀' i

/-- Bridge from two-vertex sparse LP residual inequalities to four-vertex residual magnitude
bounds over $\{-\bar\phi_i, \bar\phi_i\} \times \{\underline y_0, \overline y_0\}$ for any
monitored bus $i \in \mathcal{N}$ when $\bar\phi_i \ge 0$. -/
theorem IsSparseSynthesisLPFeasible.residual_vertex_abs_le (h : IsSparseSynthesisLPFeasible ι M H
    d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    (hφBar : ∀ i : Fin N, 0 ≤ φBar i) (i : Fin N) {φ' : ℝ} (hφ' : φ' ∈ ({-φBar i, φBar i} : Set ℝ))
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    |φ' + y₀' + ∑ c : Fin m, sparseFullSensitivity H ι i c * (qPhi c + y₀' * qY c)| ≤ μ i := by
  have hmv : y₀' + (sparseFullSensitivity H ι *ᵥ (qPhi + y₀' • qY)) i =
      y₀' + ∑ c, sparseFullSensitivity H ι i c * (qPhi c + y₀' * qY c) := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbd := h.residual_vertex_bounds hy₀' i; rw [hmv] at hbd
  simpa only [← add_assoc] using (forall_pair_neg_self_abs_add_le_iff (hφBar i)).mpr hbd φ' hφ'

/-- Induced four-vertex residual magnitude bound at actuated inverter bus $\iota(a)$. -/
theorem IsSparseSynthesisLPFeasible.residual_act_vertex_abs_le (h : IsSparseSynthesisLPFeasible ι M
    H d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    (hφBar : ∀ i : Fin N, 0 ≤ φBar i) (a : Fin m)
    {φ' : ℝ} (hφ' : φ' ∈ ({-φBar (ι a), φBar (ι a)} : Set ℝ))
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) :
    |φ' + y₀' + ∑ c : Fin m, sparseActuatedSensitivity H ι a c * (qPhi c + y₀' * qY c)| ≤
      μ (ι a) := by
  simpa only [sparseActuatedSensitivity_apply, sparseFullSensitivity_apply] using
    h.residual_vertex_abs_le hφBar (ι a) hφ' hy₀'

/-- Voltage certificate upper bound $\sum_{c=1}^m A_{ic} + \mu_i \le b_i$ for all $N$ buses. -/
theorem IsSparseSynthesisLPFeasible.envelope_le_b (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (i : Fin N) :
    (∑ c : Fin m, A i c) + μ i ≤ b i := h.2.2.2.2.1 i

/-- Initial state-box bound $|z_{0,a}| \le r_{z,a}$ at inverter bus $a$. -/
theorem IsSparseSynthesisLPFeasible.init_le_rz (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a : Fin m) :
    |z₀ a| ≤ r_z a := (h.2.2.2.2.2.1 a).1

/-- Linear inward-pointing droop condition $d_a b_{\iota(a)} \le r_{z,a}$ at inverter bus $a$. -/
theorem IsSparseSynthesisLPFeasible.droop_b_le_rz (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a : Fin m) :
    d_I a * b (ι a) ≤ r_z a := (h.2.2.2.2.2.1 a).2.1

/-- Radius lower bound $\underline r_a \le r_{z,a}$ at inverter bus $a$. -/
theorem IsSparseSynthesisLPFeasible.rLo_le_rz (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a : Fin m) :
    rLo a ≤ r_z a := (h.2.2.2.2.2.1 a).2.2

/-- Strict positivity `IsPosRadii r_z` for any feasible sparse LP solution when
$\underline r_a > 0$. -/
theorem IsSparseSynthesisLPFeasible.isPosRadii (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (hrLo : ∀ a : Fin m, 0 < rLo a) :
    IsPosRadii r_z := isPosRadii_of_pos_of_le hrLo h.rLo_le_rz

/-- Two-vertex inverter reserve inequalities at inverter bus $a$ from
`IsSparseSynthesisLPFeasible`. -/
theorem IsSparseSynthesisLPFeasible.reserve_vertex_bounds (h : IsSparseSynthesisLPFeasible ι M H d_I
    z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (a : Fin m) :
    -QMax a + (∑ c : Fin m, V a c) ≤ qPhi a + y₀' * qY a ∧
      qPhi a + y₀' * qY a ≤ QMax a - (∑ c : Fin m, V a c) := h.2.2.2.2.2.2.1 y₀' hy₀' a

/-- Upper inverter reserve inequality $q_{\phi,a} + y'_0 q_{y,a} + \sum_c V_{ac} \le Q_a^{\max}$.
-/
theorem IsSparseSynthesisLPFeasible.reserve_vertex_pos_le (h : IsSparseSynthesisLPFeasible ι M H d_I
    z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (a : Fin m) :
    qPhi a + y₀' * qY a + ∑ c : Fin m, V a c ≤ QMax a := by
  linarith [(h.reserve_vertex_bounds hy₀' a).2]

/-- Lower inverter reserve inequality $-(q_{\phi,a} + y'_0 q_{y,a}) + \sum_c V_{ac} \le
Q_a^{\max}$. -/
theorem IsSparseSynthesisLPFeasible.reserve_vertex_neg_le (h : IsSparseSynthesisLPFeasible ι M H d_I
    z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    {y₀' : ℝ} (hy₀' : y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ)) (a : Fin m) :
    -(qPhi a + y₀' * qY a) + ∑ c : Fin m, V a c ≤ QMax a := by
  linarith [(h.reserve_vertex_bounds hy₀' a).1]

/-- Diagonal feedback-shaping predicate `IsDiagShaped` at the actuated inverter buses extracted
from `IsSparseSynthesisLPFeasible`. -/
theorem IsSparseSynthesisLPFeasible.isDiagShaped (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) :
    IsDiagShaped αLo αHi r_z (scaledVoltageSensitivity (sparseActuatedSensitivity H ι) U) :=
  h.2.2.2.2.2.2.2.1

/-- Nonnegativity $\mu_i \ge 0$ of residual bounds across all $N$ buses. -/
theorem IsSparseSynthesisLPFeasible.mu_nonneg (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (i : Fin N) : 0 ≤ μ i :=
  (h.2.2.2.2.2.2.2.2.1 i).1

/-- Nonnegativity $b_i \ge 0$ of voltage certificates across all $N$ buses. -/
theorem IsSparseSynthesisLPFeasible.b_nonneg (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo
    y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (i : Fin N) : 0 ≤ b i := (h.2.2.2.2.2.2.2.2.1 i).2

/-- Nonnegativity $r_{z,a} \ge 0$ of virtual state-box radii at inverter buses. -/
theorem IsSparseSynthesisLPFeasible.rz_nonneg (h : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar
    y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY) (a : Fin m) : 0 ≤ r_z a :=
  h.2.2.2.2.2.2.2.2.2 a

end SparseLPProjections

/-- Exact specialization equivalence under full actuation ($m = N$, $\iota = \mathrm{refl}$):
`IsSparseSynthesisLPFeasible` coincides identically with `IsJointSynthesisLPFeasible`. -/
theorem isSparseSynthesisLPFeasible_refl_iff {N : ℕ} (M : Set (Fin N × Fin N))
    (H : Matrix (Fin N) (Fin N) ℝ) (d z₀ φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ)
    (rLo QMax αLo αHi : Fin N → ℝ) (U V A : Matrix (Fin N) (Fin N) ℝ)
    (μ b r_z qPhi qY : Fin N → ℝ) :
    IsSparseSynthesisLPFeasible (Function.Embedding.refl (Fin N)) M H d z₀ φBar y₀Lo y₀Hi
        rLo QMax αLo αHi U V A μ b r_z qPhi qY ↔
      IsJointSynthesisLPFeasible M H d z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
        U A V μ r_z b qPhi qY := by
  rw [isSparseSynthesisLPFeasible_iff, isJointSynthesisLPFeasible_iff,
    sparseFullSensitivity_refl, sparseActuatedSensitivity_refl]
  simp only [Function.Embedding.refl_apply]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i ↦ ⟨(h9 i).1, (h9 i).2, h10 i⟩⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i ↦ ⟨(h9 i).1, (h9 i).2.1⟩, fun i ↦ (h9 i).2.2⟩⟩

/-- Convexity of the feasible polyhedron of `IsSparseSynthesisLPFeasible` in the sparse joint
decision tuple $(U, V, A, \mu, b, r_z, q_\phi, q_y)$. -/
theorem convex_isSparseSynthesisLPFeasible {m N : ℕ} (ι : Fin m ↪ Fin N)
    (M : Set (Fin m × Fin m)) (H : Matrix (Fin N) (Fin N) ℝ) (d_I z₀ : Fin m → ℝ)
    (φBar : Fin N → ℝ) (y₀Lo y₀Hi : ℝ) (rLo QMax αLo αHi : Fin m → ℝ) :
    Convex ℝ
      { x : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ×
          Matrix (Fin N) (Fin m) ℝ × (Fin N → ℝ) × (Fin N → ℝ) ×
          (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) |
        IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
          x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
          x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 } := by
  rw [convex_iff_forall_pos]
  rintro ⟨U₁, V₁, A₁, μ₁, b₁, rz₁, qPhi₁, qY₁⟩ hx
    ⟨U₂, V₂, A₂, μ₂, b₂, rz₂, qPhi₂, qY₂⟩ hy c₁ c₂ hc₁ hc₂ hcsum
  rw [Set.mem_ofPred_eq, isSparseSynthesisLPFeasible_iff] at hx hy ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk] at hx hy ⊢
  obtain ⟨h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x⟩ := hx
  obtain ⟨h1y, h2y, h3y, h4y, h5y, h6y, h7y, h8y, h9y, h10y⟩ := hy
  have hconst : ∀ s : ℝ, c₁ * s + c₂ * s = s := fun s ↦ by linear_combination s * hcsum
  refine ⟨fun a c hac ↦ by simp [h1x a c hac, h1y a c hac], fun i c ↦ ?_, fun a c ↦ ?_,
    fun y₀' hy₀' i ↦ ?_, fun i ↦ ?_, fun a ↦ ?_, fun y₀' hy₀' a ↦ ?_, fun a ↦ ?_,
    fun i ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨hAx, hWxLo, hWxHi⟩ := h2x i c; obtain ⟨hAy, hWyLo, hWyHi⟩ := h2y i c
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hc₁.le hAx) (mul_nonneg hc₂.le hAy), by nlinarith, by nlinarith⟩
  · obtain ⟨hVx, hUxLo, hUxHi⟩ := h3x a c; obtain ⟨hVy, hUyLo, hUyHi⟩ := h3y a c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hc₁.le hVx) (mul_nonneg hc₂.le hVy), by nlinarith, by nlinarith⟩
  · obtain ⟨hRxLo, hRxHi⟩ := h4x y₀' hy₀' i; obtain ⟨hRyLo, hRyHi⟩ := h4y y₀' hy₀' i
    have hvec : (c₁ • qPhi₁ + c₂ • qPhi₂) + y₀' • (c₁ • qY₁ + c₂ • qY₂) =
        c₁ • (qPhi₁ + y₀' • qY₁) + c₂ • (qPhi₂ + y₀' • qY₂) := by
      ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hconst y₀', hconst (φBar i)], by nlinarith [hconst y₀', hconst (φBar i)]⟩
  · have hsum : ∑ c, (c₁ • A₁ + c₂ • A₂) i c = c₁ * (∑ c, A₁ i c) + c₂ * (∑ c, A₂ i c) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (h5x i) hc₁.le, mul_le_mul_of_nonneg_left (h5y i) hc₂.le]
  · obtain ⟨hzx, hdbx, hrLox⟩ := h6x a; obtain ⟨hzy, hdby, hrLoy⟩ := h6y a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hconst |z₀ a|], by nlinarith, by nlinarith [hconst (rLo a)]⟩
  · obtain ⟨hQxLo, hQxHi⟩ := h7x y₀' hy₀' a; obtain ⟨hQyLo, hQyHi⟩ := h7y y₀' hy₀' a
    have hsum : ∑ c, (c₁ • V₁ + c₂ • V₂) a c = c₁ * (∑ c, V₁ a c) + c₂ * (∑ c, V₂ a c) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hconst (QMax a)], by nlinarith [hconst (QMax a)]⟩
  · obtain ⟨hDxLo, hDxHi⟩ := h8x a; obtain ⟨hDyLo, hDyHi⟩ := h8y a
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hc₁.le (h9x i).1) (mul_nonneg hc₂.le (h9y i).1),
      add_nonneg (mul_nonneg hc₁.le (h9x i).2) (mul_nonneg hc₂.le (h9y i).2)⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc₁.le (h10x a)) (mul_nonneg hc₂.le (h10y a))

/-- Separable regularized $\ell_1$ objective
$\|b\|_1 + \varepsilon_r \|r_z\|_1 + \varepsilon_A \|A\|_{1,1} + \varepsilon_V \|V\|_{1,1}$ of the
sparse joint synthesis linear program, with $b \in \mathbb{R}^N$, $r_z \in \mathbb{R}^m$,
$A \in \mathbb{R}^{N \times m}$, and $V \in \mathbb{R}^{m \times m}$. -/
noncomputable def sparseSynthesisLPObjective {m N : ℕ} (ε_r ε_A ε_V : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
    (b : Fin N → ℝ) (r_z : Fin m → ℝ) : ℝ :=
  (∑ i, |b i|) + ε_r * (∑ a, |r_z a|) + ε_A * (∑ i, ∑ c, |A i c|) + ε_V * (∑ a, ∑ c, |V a c|)

/-- Definitional unfolding of `sparseSynthesisLPObjective`. -/
theorem sparseSynthesisLPObjective_def {m N : ℕ} (ε_r ε_A ε_V : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
    (b : Fin N → ℝ) (r_z : Fin m → ℝ) :
    sparseSynthesisLPObjective ε_r ε_A ε_V V A b r_z =
      (∑ i, |b i|) + ε_r * (∑ a, |r_z a|) + ε_A * (∑ i, ∑ c, |A i c|) +
        ε_V * (∑ a, ∑ c, |V a c|) := rfl

/-- Evaluation of `sparseSynthesisLPObjective`. -/
@[simp, grind =] theorem sparseSynthesisLPObjective_apply {m N : ℕ} (ε_r ε_A ε_V : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
    (b : Fin N → ℝ) (r_z : Fin m → ℝ) :
    sparseSynthesisLPObjective ε_r ε_A ε_V V A b r_z =
      (∑ i, |b i|) + ε_r * (∑ a, |r_z a|) + ε_A * (∑ i, ∑ c, |A i c|) +
        ε_V * (∑ a, ∑ c, |V a c|) := rfl

/-- Nonnegativity of `sparseSynthesisLPObjective` for $\varepsilon_r, \varepsilon_A,
\varepsilon_V \ge 0$. -/
theorem sparseSynthesisLPObjective_nonneg {m N : ℕ} {ε_r ε_A ε_V : ℝ}
    (hε_r : 0 ≤ ε_r) (hε_A : 0 ≤ ε_A) (hε_V : 0 ≤ ε_V)
    (V : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
    (b : Fin N → ℝ) (r_z : Fin m → ℝ) :
    0 ≤ sparseSynthesisLPObjective ε_r ε_A ε_V V A b r_z := by
  rw [sparseSynthesisLPObjective_apply]
  refine add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg hε_r (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) ?_) ?_ <;>
    exact mul_nonneg ‹_› (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Exact full-bus voltage envelope $|y_{\mathcal{N}, i}(t)| \le \sum_{c=1}^m A_{ic} + \mu_i$
from sparse normalized virtual state bounds $|\xi_c(t)| \le 1$, valid at all $N$ monitored buses
including unactuated buses $i \notin \mathrm{range}(\iota)$. -/
theorem abs_sparse_voltage_le_envelope_of_bounds {m N : ℕ} {ι : Fin m ↪ Fin N}
    {H : Matrix (Fin N) (Fin N) ℝ} {G_I U : Matrix (Fin m) (Fin m) ℝ}
    {A : Matrix (Fin N) (Fin m) ℝ} {r_z qPhi qY : Fin m → ℝ} {φBar μ : Fin N → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {z_I : ℝ → Fin m → ℝ} {φ y_N : ℝ → Fin N → ℝ}
    (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi) (hr : IsPosRadii r_z)
    (hU : U = scaledCoordMatrix G_I r_z)
    (hEnv : ∀ i c, -A i c ≤ (sparseFullSensitivity H ι * U) i c ∧
      (sparseFullSensitivity H ι * U) i c ≤ A i c)
    (hRes : ∀ i, ∀ φ' ∈ ({-φBar i, φBar i} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
      |φ' + y₀' + ∑ c, sparseFullSensitivity H ι i c * (qPhi c + y₀' * qY c)| ≤ μ i)
    (hz : ∀ t ≥ 0, z_I t ∈ stateBox r_z)
    (hφ : ∀ t ≥ 0, ∀ i, φ t i ∈ Set.Icc (-φBar i) (φBar i))
    (hy : ∀ t ≥ 0, y_N t = voltageOutput H
      ((selectionMatrix ι)ᵀ *ᵥ virtualCommand G_I z_I (affineFeedforward qPhi qY y₀) t)
      (φ t) (y₀ t))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : |y_N t i| ≤ (∑ c : Fin m, A i c) + μ i := by
  obtain ⟨hy_eq, hξ⟩ := voltageOutput_sparse_virtualCommand_normalized H ι hr hU (hz t ht)
  let ξ := normalizedVirtualState (z_I t) r_z
  have hmul_sum : ∀ y₀' : ℝ, ∑ c, sparseFullSensitivity H ι i c * (y₀' * qY c) =
      y₀' * ∑ c, sparseFullSensitivity H ι i c * qY c := fun y₀' ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hyi : y_N t i = ((sparseFullSensitivity H ι * U) *ᵥ ξ) i +
      (φ t i + (∑ c, sparseFullSensitivity H ι i c * qPhi c) +
        y₀ t * (1 + ∑ c, sparseFullSensitivity H ι i c * qY c)) := by
    have hrow := congrFun ((hy t ht).trans hy_eq) i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib] at hrow ⊢
    rw [hrow, hmul_sum]; ring
  have hW_sum : |((sparseFullSensitivity H ι * U) *ᵥ ξ) i| ≤ ∑ c, A i c := by
    have h1 : |((sparseFullSensitivity H ι * U) *ᵥ ξ) i| ≤
        ∑ c, |(sparseFullSensitivity H ι * U) i c * ξ c| := by
      simpa only [Matrix.mulVec, dotProduct] using
        Finset.abs_sum_le_sum_abs (fun c ↦ (sparseFullSensitivity H ι * U) i c * ξ c) Finset.univ
    refine h1.trans (Finset.sum_le_sum fun c _ ↦ ?_); rw [abs_mul]
    linarith [abs_le.mpr (hEnv i c),
      mul_le_mul_of_nonneg_left (hξ c) (abs_nonneg ((sparseFullSensitivity H ι * U) i c))]
  have hr_le : |φ t i + (∑ c, sparseFullSensitivity H ι i c * qPhi c) +
      y₀ t * (1 + ∑ c, sparseFullSensitivity H ι i c * qY c)| ≤ μ i := by
    refine abs_biaffine_le_of_vertices (hφ t ht i) (hHead.mem_Icc ht) fun φ' hφ' y₀' hy₀' ↦ ?_
    have hrewrite : φ' + (∑ c, sparseFullSensitivity H ι i c * qPhi c) +
          y₀' * (1 + ∑ c, sparseFullSensitivity H ι i c * qY c) =
        φ' + y₀' + ∑ c, sparseFullSensitivity H ι i c * (qPhi c + y₀' * qY c) := by
      simp only [mul_add, Finset.sum_add_distrib]; rw [hmul_sum]; ring
    rw [hrewrite]; exact hRes i φ' hφ' y₀' hy₀'
  rw [hyi]; exact (abs_add_le _ _).trans (add_le_add hW_sum hr_le)

/-- All-bus safety, communication-sparsity, state-box invariance, inverter reactive-power reserve,
zero unactuated injection, and all-bus voltage certificates for any feasible solution of
`IsSparseSynthesisLPFeasible` with an arbitrary full sensitivity matrix $H$ and componentwise
disturbance bounds $\phi(t) \in [-\bar\phi, \bar\phi]$. -/
theorem sparse_synthesis_certificates_of_bounds {m N : ℕ} (ι : Fin m ↪ Fin N)
    {τ_I : Fin m → ℝ} {K_I : Fin m → ℝ → ℝ} {d_I KBar_I : Fin m → ℝ}
    {M : Set (Fin m × Fin m)} {H : Matrix (Fin N) (Fin N) ℝ}
    {U V G_I : Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin N) (Fin m) ℝ}
    {φBar μ b : Fin N → ℝ} {rLo QMax αLo αHi r_z qPhi qY : Fin m → ℝ}
    {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} {φ y_N q_g : ℝ → Fin N → ℝ} {z_I y_I q_I : ℝ → Fin m → ℝ}
    (hτ : ∀ a, 0 < τ_I a) (hrLo : ∀ a, 0 < rLo a)
    (hK : IsSectorBoundedDroop K_I d_I KBar_I) (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hφBar : ∀ i, 0 ≤ φBar i) (hφ : ∀ t ≥ 0, ∀ i, φ t i ∈ Set.Icc (-φBar i) (φBar i))
    (hFeas : IsSparseSynthesisLPFeasible ι M H d_I (z_I 0) φBar y₀Lo y₀Hi rLo QMax αLo αHi
      U V A μ b r_z qPhi qY)
    (hG : G_I = recoveredCoordMatrix U r_z)
    (hqI : q_I = virtualCommand G_I z_I (affineFeedforward qPhi qY y₀))
    (hqg : ∀ t ≥ 0, q_g t = (selectionMatrix ι)ᵀ *ᵥ q_I t)
    (hTraj : IsDroopTrajectory τ_I K_I y_I z_I)
    (hyN : ∀ t ≥ 0, y_N t = voltageOutput H (q_g t) (φ t) (y₀ t))
    (hyI : ∀ t ≥ 0, y_I t = selectionMatrix ι *ᵥ y_N t) :
    (∀ a c : Fin m, (a, c) ∉ M → G_I a c = 0) ∧
      (∀ t ≥ 0, ∀ a : Fin m, |z_I t a| ≤ r_z a) ∧
      (∀ t ≥ 0, ∀ a : Fin m, |q_I t a| ≤ QMax a) ∧
      (∀ t ≥ 0, ∀ i : Fin N, i ∉ Set.range ι → q_g t i = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |y_N t i| ≤ b i) := by
  have hrPos : IsPosRadii r_z := hFeas.isPosRadii hrLo
  have hU : U = scaledCoordMatrix G_I r_z := by
    rw [hG, scaledCoordMatrix_recoveredCoordMatrix U hrPos]
  have hyI_vc : ∀ t ≥ 0, y_I t = voltageOutput (sparseActuatedSensitivity H ι)
      (virtualCommand G_I z_I (affineFeedforward qPhi qY y₀) t)
      (selectionMatrix ι *ᵥ φ t) (y₀ t) := fun t ht ↦ by
    rw [hyI t ht, hyN t ht, hqg t ht, hqI, selectionMatrix_mulVec_voltageOutput]
  have hz_box : ∀ t ≥ 0, z_I t ∈ stateBox r_z :=
    lem_neighborhood_forward_invariance hτ hK hHead hU rfl
      hFeas.W_act_bounds (hFeas.residual_act_vertex_abs_le hφBar)
      (fun t ht a ↦ by rw [selectionMatrix_mulVec_apply]; exact hφ t ht (ι a))
      hTraj hyI_vc (fun a ↦ hFeas.envelope_le_b (ι a))
      hFeas.init_le_rz hFeas.droop_b_le_rz hrLo hFeas.rLo_le_rz
  have hyN_vc : ∀ t ≥ 0, y_N t = voltageOutput H
      ((selectionMatrix ι)ᵀ *ᵥ virtualCommand G_I z_I (affineFeedforward qPhi qY y₀) t)
      (φ t) (y₀ t) := fun t ht ↦ by rw [hyN t ht, hqg t ht, hqI]
  refine ⟨sparse_of_scaledCoordMatrix hrPos hU fun a c hac ↦ hFeas.sparse_U hac,
    fun t ht a ↦ (mem_stateBox_iff.mp (hz_box t ht)) a,
    fun t ht a ↦ prop_neighborhood_inverter_limits_of_vertices hrPos hU hHead
      hFeas.U_bounds (fun _ hy₀' c ↦ hFeas.reserve_vertex_pos_le hy₀' c)
      (fun _ hy₀' c ↦ hFeas.reserve_vertex_neg_le hy₀' c) hz_box hqI ht a,
    fun t ht i hi ↦ by rw [hqg t ht]; exact transpose_selectionMatrix_mulVec_apply_of_notMem _ _ hi,
    fun t ht i ↦ (abs_sparse_voltage_le_envelope_of_bounds hHead hrPos hU hFeas.W_full_bounds
      (hFeas.residual_vertex_abs_le hφBar) hz_box hφ hyN_vc ht i).trans (hFeas.envelope_le_b i)⟩

/-- Single-feeder radial DistFlow specialization of `sparse_synthesis_certificates_of_bounds`
with $H = \mathrm{sensitivityMatrix}\ X\ X'$ and disturbance envelope
$\bar\phi = \mathrm{exogenousPhiBound}\ R\ X\ R'\ X'\ \bar\rho\ \bar q_c$. -/
theorem sparse_synthesis_certificates {m N : ℕ} (ι : Fin m ↪ Fin N)
    {τ_I : Fin m → ℝ} {R X R' X' : Fin N → ℝ} {rLo : Fin m → ℝ}
    {K_I : Fin m → ℝ → ℝ} {d_I KBar_I : Fin m → ℝ}
    {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ} {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    {M : Set (Fin m × Fin m)} {QMax αLo αHi : Fin m → ℝ} {U V G_I : Matrix (Fin m) (Fin m) ℝ}
    {A : Matrix (Fin N) (Fin m) ℝ} {μ b : Fin N → ℝ} {r_z qPhi qY : Fin m → ℝ}
    {y_N q_g : ℝ → Fin N → ℝ} {z_I y_I q_I : ℝ → Fin m → ℝ}
    (hτ : ∀ a, 0 < τ_I a) (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k)
    (hX' : ∀ k, 0 ≤ X' k) (hrLo : ∀ a, 0 < rLo a) (hK : IsSectorBoundedDroop K_I d_I KBar_I)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar) (hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi)
    (hFeas : IsSparseSynthesisLPFeasible ι M (sensitivityMatrix X X') d_I (z_I 0)
      (exogenousPhiBound R X R' X' ρBar qcBar) y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY)
    (hG : G_I = recoveredCoordMatrix U r_z)
    (hqI : q_I = virtualCommand G_I z_I (affineFeedforward qPhi qY y₀))
    (hqg : ∀ t ≥ 0, q_g t = (selectionMatrix ι)ᵀ *ᵥ q_I t)
    (hTraj : IsDroopTrajectory τ_I K_I y_I z_I)
    (hyN : ∀ t ≥ 0, y_N t = voltageOutput (sensitivityMatrix X X') (q_g t)
      (exogenousPhi R X R' X' (ρ t) (q_c t)) (y₀ t))
    (hyI : ∀ t ≥ 0, y_I t = selectionMatrix ι *ᵥ y_N t) :
    (∀ a c : Fin m, (a, c) ∉ M → G_I a c = 0) ∧
      (∀ t ≥ 0, ∀ a : Fin m, |z_I t a| ≤ r_z a) ∧
      (∀ t ≥ 0, ∀ a : Fin m, |q_I t a| ≤ QMax a) ∧
      (∀ t ≥ 0, ∀ i : Fin N, i ∉ Set.range ι → q_g t i = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin N, |y_N t i| ≤ b i) :=
  sparse_synthesis_certificates_of_bounds ι hτ hrLo hK hHead
    (exogenousPhiBound_nonneg hR hX hR' hX' hExo.ρBar_nonneg hExo.qcBar_nonneg)
    (fun _ ht i ↦ abs_le.mp (abs_exogenousPhi_le hR hX hR' hX' hExo ht i))
    hFeas hG hqI hqg hTraj hyN hyI

/-- Constructive feasibility of `IsSparseSynthesisLPFeasible` whenever $-H$ is positive definite,
the communication mask $\mathcal{M}$ contains the diagonal $(a, a) \in \mathcal{M}$, the shaping
gains satisfy $0 < \underline\alpha_a \le \bar\alpha_a$ with actuated-bus small-gain condition
$d_a \sum_c (|H_{\iota(a), \iota(c)}| / |H_{\iota(c), \iota(c)}|) \underline\alpha_c < 1$, and
the reactive reserves $Q_a^{\max}$ cover $(\underline\alpha_a / |H_{\iota(a), \iota(a)}|) R_0$.
-/
theorem exists_isSparseSynthesisLPFeasible_of_posDef {m N : ℕ} (ι : Fin m ↪ Fin N)
    {M : Set (Fin m × Fin m)} (hMask : ∀ a : Fin m, (a, a) ∈ M)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : (-H).PosDef)
    {d_I z₀ : Fin m → ℝ} {φBar : Fin N → ℝ} (hφBar : ∀ i : Fin N, 0 ≤ φBar i)
    (y₀Lo y₀Hi : ℝ) {rLo QMax αLo αHi : Fin m → ℝ}
    (hαLo : ∀ a : Fin m, 0 < αLo a) (hαLe : ∀ a : Fin m, αLo a ≤ αHi a)
    (hSmallGain : ∀ a : Fin m, d_I a * (∑ c : Fin m,
      (|H (ι a) (ι c)| / |H (ι c) (ι c)|) * αLo c) < 1)
    (hQMax :
      let μ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
      let θ := fun a ↦ d_I a * (∑ c : Fin m, (|H (ι a) (ι c)| / |H (ι c) (ι c)|) * αLo c)
      let R₀ := ∑ k : Fin m, max (max |z₀ k| (rLo k)) (d_I k * μ (ι k) / (1 - θ k))
      ∀ a : Fin m, (αLo a / |H (ι a) (ι a)|) * R₀ ≤ QMax a) :
    ∃ (U V : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
      (μ b : Fin N → ℝ) (r_z qPhi qY : Fin m → ℝ),
      IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
        U V A μ b r_z qPhi qY := by
  let μ : Fin N → ℝ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
  let θ : Fin m → ℝ := fun a ↦ d_I a * (∑ c, (|H (ι a) (ι c)| / |H (ι c) (ι c)|) * αLo c)
  let rReq : Fin m → ℝ := fun k ↦ max (max |z₀ k| (rLo k)) (d_I k * μ (ι k) / (1 - θ k))
  have hrReq_nn : ∀ k, 0 ≤ rReq k := fun k ↦
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  let R₀ : ℝ := ∑ k, rReq k
  have hR₀_nn : 0 ≤ R₀ := Finset.sum_nonneg fun k _ ↦ hrReq_nn k
  have hrReq_le : ∀ a, rReq a ≤ R₀ := fun a ↦
    Finset.single_le_sum (fun k _ ↦ hrReq_nn k) (Finset.mem_univ a)
  have hH_diag : ∀ c, H (ι c) (ι c) < 0 := fun c ↦ by
    simpa only [sparseActuatedSensitivity_apply] using
      sparseActuatedSensitivity_diag_neg_of_posDef hH ι c
  have hH_abs_pos : ∀ c, 0 < |H (ι c) (ι c)| := fun c ↦ abs_pos.mpr (hH_diag c).ne
  let γ : Fin m → ℝ := fun c ↦ αLo c / |H (ι c) (ι c)|
  have hγ_pos : ∀ c, 0 < γ c := fun c ↦ div_pos (hαLo c) (hH_abs_pos c)
  let r_z : Fin m → ℝ := fun _ ↦ R₀
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun c ↦ γ c * R₀)
  let A : Matrix (Fin N) (Fin m) ℝ := fun i c ↦ |(sparseFullSensitivity H ι * U) i c|
  let b : Fin N → ℝ := fun i ↦ (∑ c, A i c) + μ i
  have hU_nn : ∀ a c, 0 ≤ U a c := fun a c ↦ by
    dsimp only [U]
    by_cases hac : a = c
    · subst hac; rw [Matrix.diagonal_apply_eq]; exact mul_nonneg (hγ_pos a).le hR₀_nn
    · rw [Matrix.diagonal_apply_ne _ hac]
  have hHU_apply : ∀ i c, (sparseFullSensitivity H ι * U) i c = H i (ι c) * (γ c * R₀) :=
    fun i c ↦ by dsimp only [U]; rw [Matrix.mul_diagonal, sparseFullSensitivity_apply]
  refine ⟨U, U, A, μ, b, r_z, 0, 0, isSparseSynthesisLPFeasible_iff.mpr
    ⟨fun a c hac ↦ Matrix.diagonal_apply_ne _ fun h ↦ hac (h ▸ hMask a),
      fun _ _ ↦ ⟨abs_nonneg _, neg_abs_le _, le_abs_self _⟩,
      fun a c ↦ ⟨hU_nn a c, by linarith [hU_nn a c], le_rfl⟩, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_,
      ?_, fun _ ↦ hR₀_nn⟩⟩
  · intro y₀' hy₀' i
    have hmv0 : (sparseFullSensitivity H ι *ᵥ ((0 : Fin m → ℝ) + y₀' • (0 : Fin m → ℝ))) i = 0 :=
      by simp
    have hy0_abs : |y₀'| ≤ feederHeadUniformBound y₀Lo y₀Hi := by
      rw [feederHeadUniformBound_apply]
      rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
      · exact le_max_left _ _
      · rw [Set.mem_singleton_iff.mp hs]; exact le_max_right _ _
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy0_abs
    rw [hmv0, add_zero]; dsimp only [μ]; exact ⟨by linarith, by linarith⟩
  · intro a
    have ha_le := hrReq_le a
    refine ⟨((le_max_left _ _).trans (le_max_left _ _)).trans ha_le, ?_,
      ((le_max_right _ _).trans (le_max_left _ _)).trans ha_le⟩
    have hAsum : ∑ c, A (ι a) c = (∑ c, (|H (ι a) (ι c)| / |H (ι c) (ι c)|) * αLo c) * R₀ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [A, γ]
      rw [hHU_apply (ι a) c, abs_mul, abs_mul, abs_of_pos (hγ_pos c), abs_of_nonneg hR₀_nn]; ring
    have hmul := (div_le_iff₀ (sub_pos.mpr (hSmallGain a))).mp
      ((le_max_right _ _).trans ha_le)
    dsimp only [b, r_z, θ] at hmul ⊢; rw [hAsum]; nlinarith
  · intro _ _ a
    have hVsum : ∑ c, U a c = (αLo a / |H (ι a) (ι a)|) * R₀ :=
      (Finset.sum_eq_single a (fun c _ hca ↦ Matrix.diagonal_apply_ne _ hca.symm)
        (fun ha ↦ absurd (Finset.mem_univ a) ha)).trans (Matrix.diagonal_apply_eq _ a)
    rw [hVsum]; simp only [Pi.zero_apply, mul_zero, add_zero]
    exact ⟨by linarith [hQMax a], by linarith [hQMax a]⟩
  · intro a
    have hdiag : (sparseActuatedSensitivity H ι * U) a a = -αLo a * R₀ := by
      rw [Matrix.mul_diagonal, sparseActuatedSensitivity_apply]
      dsimp only [γ]; rw [abs_of_neg (hH_diag a)]; field_simp [(hH_diag a).ne]
    rw [hdiag]; dsimp only [r_z]; exact ⟨by nlinarith [hαLe a, hR₀_nn], le_rfl⟩
  · intro i
    have hμ_nn : 0 ≤ μ i := add_nonneg (hφBar i) (feederHeadUniformBound_nonneg y₀Lo y₀Hi)
    exact ⟨hμ_nn, add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hμ_nn⟩

/-- Purely local diagonal-mask constructive feasibility corollary for `IsSparseSynthesisLPFeasible`
whenever $-H$ is positive definite. -/
theorem exists_isSparseSynthesisLPFeasible_diagonal_mask {m N : ℕ} (ι : Fin m ↪ Fin N)
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : (-H).PosDef)
    {d_I z₀ : Fin m → ℝ} {φBar : Fin N → ℝ} (hφBar : ∀ i : Fin N, 0 ≤ φBar i)
    (y₀Lo y₀Hi : ℝ) {rLo QMax αLo αHi : Fin m → ℝ}
    (hαLo : ∀ a : Fin m, 0 < αLo a) (hαLe : ∀ a : Fin m, αLo a ≤ αHi a)
    (hSmallGain : ∀ a : Fin m, d_I a * (∑ c : Fin m,
      (|H (ι a) (ι c)| / |H (ι c) (ι c)|) * αLo c) < 1)
    (hQMax :
      let μ := fun i ↦ φBar i + feederHeadUniformBound y₀Lo y₀Hi
      let θ := fun a ↦ d_I a * (∑ c : Fin m, (|H (ι a) (ι c)| / |H (ι c) (ι c)|) * αLo c)
      let R₀ := ∑ k : Fin m, max (max |z₀ k| (rLo k)) (d_I k * μ (ι k) / (1 - θ k))
      ∀ a : Fin m, (αLo a / |H (ι a) (ι a)|) * R₀ ≤ QMax a) :
    ∃ (U V : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
      (μ b : Fin N → ℝ) (r_z qPhi qY : Fin m → ℝ),
      IsSparseSynthesisLPFeasible ι { p : Fin m × Fin m | p.1 = p.2 } H d_I z₀ φBar y₀Lo y₀Hi
        rLo QMax αLo αHi U V A μ b r_z qPhi qY :=
  exists_isSparseSynthesisLPFeasible_of_posDef ι (fun _ ↦ rfl) hH hφBar y₀Lo y₀Hi hαLo hαLe
    hSmallGain hQMax

end SparseSynthesisLP

/-! ### 3. Multi-feeder block-diagonal sensitivity and 26-bus SimBench rural topology -/

section MultiFeederAndSimBench

/-- Canonical index equivalence decomposing a global bus index over $K$ radial feeders of lengths
`feederLen : Fin K → ℕ` into its feeder index and intra-feeder bus offset. -/
def feederIndexEquiv {K : ℕ} (feederLen : Fin K → ℕ) :
    Fin (∑ f : Fin K, feederLen f) ≃ (f : Fin K) × Fin (feederLen f) :=
  finSigmaFinEquiv.symm

/-- Feeder assignment map `busFeeder feederLen i` identifying which radial feeder owns bus `i`. -/
def busFeeder {K : ℕ} (feederLen : Fin K → ℕ) (i : Fin (∑ f : Fin K, feederLen f)) : Fin K :=
  (feederIndexEquiv feederLen i).1

/-- Intra-feeder position offset `busOffset feederLen i` of bus `i` within its radial feeder. -/
def busOffset {K : ℕ} (feederLen : Fin K → ℕ) (i : Fin (∑ f : Fin K, feederLen f)) :
    Fin (feederLen (busFeeder feederLen i)) :=
  (feederIndexEquiv feederLen i).2

/-- Reindex identity between `finSigmaFinEquiv ⟨busFeeder feederLen i, busOffset feederLen i⟩`
and `i`. -/
@[simp] theorem finSigmaFinEquiv_busFeeder_busOffset {K : ℕ} (feederLen : Fin K → ℕ)
    (i : Fin (∑ f : Fin K, feederLen f)) :
    finSigmaFinEquiv ⟨busFeeder feederLen i, busOffset feederLen i⟩ = i :=
  finSigmaFinEquiv.apply_symm_apply i

/-- Aggregate multi-feeder reactive-power sensitivity matrix
$H = \mathrm{blkdiag}(H_{F_1}, \dots, H_{F_K})$ over $K$ independent radial feeders sharing a
common substation head bus, formed via `Matrix.blockDiagonal'` and reindexed by
`finSigmaFinEquiv`. -/
noncomputable def multiFeederSensitivity {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ) :
    Matrix (Fin (∑ f : Fin K, feederLen f)) (Fin (∑ f : Fin K, feederLen f)) ℝ :=
  (Matrix.blockDiagonal' fun f ↦ sensitivityMatrix (X_f f) (X'_f f)).reindex
    finSigmaFinEquiv finSigmaFinEquiv

/-- Definitional unfolding of `multiFeederSensitivity`. -/
theorem multiFeederSensitivity_def {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ) :
    multiFeederSensitivity feederLen X_f X'_f =
      (Matrix.blockDiagonal' fun f ↦ sensitivityMatrix (X_f f) (X'_f f)).reindex
        finSigmaFinEquiv finSigmaFinEquiv := rfl

/-- Intra-feeder block evaluation of `multiFeederSensitivity`: buses on the same feeder $f$
interact through `sensitivityMatrix (X_f f) (X'_f f)`. -/
@[simp, grind =] theorem multiFeederSensitivity_apply_same {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ) (f : Fin K)
    (a b : Fin (feederLen f)) :
    multiFeederSensitivity feederLen X_f X'_f
        (finSigmaFinEquiv ⟨f, a⟩) (finSigmaFinEquiv ⟨f, b⟩) =
      sensitivityMatrix (X_f f) (X'_f f) a b := by
  rw [multiFeederSensitivity_def, Matrix.reindex_apply, Matrix.submatrix_apply]; simp

/-- Cross-feeder zero-coupling property of `multiFeederSensitivity`: buses on distinct feeders
$f_1 \ne f_2$ have zero mutual reactive-power sensitivity. -/
theorem multiFeederSensitivity_apply_ne {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ) {f₁ f₂ : Fin K} (hf : f₁ ≠ f₂)
    (a : Fin (feederLen f₁)) (b : Fin (feederLen f₂)) :
    multiFeederSensitivity feederLen X_f X'_f
        (finSigmaFinEquiv ⟨f₁, a⟩) (finSigmaFinEquiv ⟨f₂, b⟩) = 0 := by
  rw [multiFeederSensitivity_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp [Matrix.blockDiagonal', hf]

/-- Cross-feeder zero-coupling property phrased directly via `busFeeder`. -/
theorem multiFeederSensitivity_eq_zero_of_busFeeder_ne {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ)
    {i j : Fin (∑ f : Fin K, feederLen f)}
    (hij : busFeeder feederLen i ≠ busFeeder feederLen j) :
    multiFeederSensitivity feederLen X_f X'_f i j = 0 := by
  rw [← finSigmaFinEquiv_busFeeder_busOffset feederLen i,
    ← finSigmaFinEquiv_busFeeder_busOffset feederLen j]
  exact multiFeederSensitivity_apply_ne feederLen X_f X'_f hij _ _

/-- Symmetry of `multiFeederSensitivity`. -/
theorem multiFeederSensitivity_isSymm {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ) :
    (multiFeederSensitivity feederLen X_f X'_f).IsSymm := by
  have hsymm : ∀ (f₁ f₂ : Fin K) (a : Fin (feederLen f₁)) (b : Fin (feederLen f₂)),
      multiFeederSensitivity feederLen X_f X'_f
          (finSigmaFinEquiv ⟨f₂, b⟩) (finSigmaFinEquiv ⟨f₁, a⟩) =
        multiFeederSensitivity feederLen X_f X'_f
          (finSigmaFinEquiv ⟨f₁, a⟩) (finSigmaFinEquiv ⟨f₂, b⟩) := by
    intro f₁ f₂ a b
    by_cases hf : f₁ = f₂
    · subst hf; rw [multiFeederSensitivity_apply_same, multiFeederSensitivity_apply_same]
      simpa [Matrix.transpose_apply] using
        (congrFun (congrFun (sensitivityMatrix_isSymm (X_f f₁) (X'_f f₁)) b) a).symm
    · rw [multiFeederSensitivity_apply_ne feederLen X_f X'_f (Ne.symm hf),
        multiFeederSensitivity_apply_ne feederLen X_f X'_f hf]
  ext i j
  rw [Matrix.transpose_apply, ← finSigmaFinEquiv_busFeeder_busOffset feederLen i,
    ← finSigmaFinEquiv_busFeeder_busOffset feederLen j]
  exact hsymm _ _ _ _

/-- Hermitian symmetry of `multiFeederSensitivity` over $\mathbb{R}$. -/
theorem multiFeederSensitivity_isHermitian {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ) :
    (multiFeederSensitivity feederLen X_f X'_f).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using multiFeederSensitivity_isSymm feederLen X_f X'_f

/-- Quadratic form decomposition
$v^\top (-H) v = \sum_{f=0}^{K-1} v_f^\top (-H_{F_f}) v_f$ for the multi-feeder block-diagonal
sensitivity matrix. -/
theorem dotProduct_neg_multiFeederSensitivity_mulVec {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ)
    (v : Fin (∑ f : Fin K, feederLen f) → ℝ) :
    v ⬝ᵥ ((-multiFeederSensitivity feederLen X_f X'_f) *ᵥ v) =
      ∑ f : Fin K,
        (fun a ↦ v (finSigmaFinEquiv ⟨f, a⟩)) ⬝ᵥ
          ((-sensitivityMatrix (X_f f) (X'_f f)) *ᵥ fun a ↦ v (finSigmaFinEquiv ⟨f, a⟩)) := by
  let e := finSigmaFinEquiv (n := feederLen)
  have hsum : ∀ g : Fin (∑ f : Fin K, feederLen f) → ℝ,
      ∑ i, g i = ∑ f, ∑ a, g (e ⟨f, a⟩) := fun g ↦ by
    rw [← Fintype.sum_equiv e (fun s ↦ g (e s)) g (fun _ ↦ rfl), ← Finset.univ_sigma_univ,
      Finset.sum_sigma]
  rw [dotProduct, hsum]
  refine Finset.sum_congr rfl fun f _ ↦ by
    rw [dotProduct]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmv : ((-multiFeederSensitivity feederLen X_f X'_f) *ᵥ v) (e ⟨f, a⟩) =
        ((-sensitivityMatrix (X_f f) (X'_f f)) *ᵥ fun b ↦ v (e ⟨f, b⟩)) a := by
      rw [Matrix.mulVec, dotProduct, hsum]
      refine (Finset.sum_eq_single f (fun f' _ hf' ↦ Finset.sum_eq_zero fun b _ ↦ ?_)
        fun hf ↦ absurd (Finset.mem_univ f) hf).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
      · rw [Matrix.neg_apply, multiFeederSensitivity_apply_ne feederLen X_f X'_f hf'.symm,
          neg_zero, zero_mul]
      · rw [Matrix.neg_apply, multiFeederSensitivity_apply_same, ← Matrix.neg_apply]
    rw [hmv]

/-- Negative definiteness of the multi-feeder block-diagonal sensitivity matrix
$H = \mathrm{blkdiag}(H_{F_1}, \dots, H_{F_K})$ whenever every feeder segment reactance satisfies
$X_{f, k} > 0$ and every lateral reactance satisfies $X'_{f, k} \ge 0$. -/
theorem negDef_multiFeederSensitivity {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ)
    (hX : ∀ f k, 0 < X_f f k) (hX' : ∀ f k, 0 ≤ X'_f f k) :
    (-multiFeederSensitivity feederLen X_f X'_f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (multiFeederSensitivity_isHermitian feederLen X_f X'_f).neg fun v hv ↦ ?_
  change 0 < v ⬝ᵥ ((-multiFeederSensitivity feederLen X_f X'_f) *ᵥ v)
  rw [dotProduct_neg_multiFeederSensitivity_mulVec]
  have hterm : ∀ f, 0 ≤ (fun a ↦ v (finSigmaFinEquiv ⟨f, a⟩)) ⬝ᵥ
      ((-sensitivityMatrix (X_f f) (X'_f f)) *ᵥ fun a ↦ v (finSigmaFinEquiv ⟨f, a⟩)) := fun f ↦ by
    simpa only [star_trivial] using (posSemidef_neg_sensitivityMatrix (fun k ↦ (hX f k).le)
      (hX' f)).dotProduct_mulVec_nonneg fun a ↦ v (finSigmaFinEquiv ⟨f, a⟩)
  have hv_ne : ∃ f₀, (fun a ↦ v (finSigmaFinEquiv ⟨f₀, a⟩)) ≠ 0 := by
    by_contra hAll; push Not at hAll; apply hv; ext i
    rw [← finSigmaFinEquiv_busFeeder_busOffset feederLen i]
    exact congrFun (hAll (busFeeder feederLen i)) (busOffset feederLen i)
  obtain ⟨f₀, hf₀⟩ := hv_ne
  exact Finset.sum_pos' (fun f _ ↦ hterm f) ⟨f₀, Finset.mem_univ f₀, by
    simpa only [star_trivial] using
      (negDef_sensitivityMatrix (hX f₀) (hX' f₀)).dotProduct_mulVec_pos hf₀⟩

/-- Invertibility (`IsUnit`) of `multiFeederSensitivity` when $X_{f, k} > 0$ and $X'_{f, k} \ge 0$.
-/
theorem isUnit_multiFeederSensitivity {K : ℕ} (feederLen : Fin K → ℕ)
    (X_f X'_f : (f : Fin K) → Fin (feederLen f) → ℝ)
    (hX : ∀ f k, 0 < X_f f k) (hX' : ∀ f k, 0 ≤ X'_f f k) :
    IsUnit (multiFeederSensitivity feederLen X_f X'_f) := by
  simpa using (negDef_multiFeederSensitivity feederLen X_f X'_f hX hX').isUnit.neg

/-- Intra-feeder communication mask `sameFeederMask feederLen ι`: two controllable inverters $a$ and
$c$ may exchange state information if and only if $\iota(a)$ and $\iota(c)$ lie on the same radial
feeder, excluding all inter-feeder communication. -/
def sameFeederMask {K m : ℕ} (feederLen : Fin K → ℕ)
    (ι : Fin m ↪ Fin (∑ f : Fin K, feederLen f)) : Set (Fin m × Fin m) :=
  { p | busFeeder feederLen (ι p.1) = busFeeder feederLen (ι p.2) }

/-- Membership characterization for `sameFeederMask`. -/
@[simp, grind =] theorem mem_sameFeederMask_iff {K m : ℕ} (feederLen : Fin K → ℕ)
    (ι : Fin m ↪ Fin (∑ f : Fin K, feederLen f)) (p : Fin m × Fin m) :
    p ∈ sameFeederMask feederLen ι ↔
      busFeeder feederLen (ι p.1) = busFeeder feederLen (ι p.2) := Iff.rfl

/-- Reflexivity $(a, a) \in \mathrm{sameFeederMask}\ \mathrm{feederLen}\ \iota$ of intra-feeder
communication. -/
theorem diag_mem_sameFeederMask {K m : ℕ} (feederLen : Fin K → ℕ)
    (ι : Fin m ↪ Fin (∑ f : Fin K, feederLen f)) (a : Fin m) :
    (a, a) ∈ sameFeederMask feederLen ι := rfl

/-- Feeder bus counts `![2, 8, 10, 6]` of the extended 26-bus, 4-feeder SimBench rural network:
Feeder 1 has 2 buses (`1, 15`), Feeder 2 has 8 buses (`8, 11, 10, 3, 16, 17, 18, 19`), Feeder 3
has 10 buses (`7, 12, 14, 6, 5, 20, 21, 22, 23, 24`), and Feeder 4 has 6 buses
(`2, 9, 13, 25, 26, 27`). -/
def simbenchFeederLen : Fin 4 → ℕ := ![2, 8, 10, 6]

/-- Exact total customer bus count $\sum_{f=0}^3 \mathrm{simbenchFeederLen}\ f = 26$. -/
@[simp] theorem sum_simbenchFeederLen : ∑ f : Fin 4, simbenchFeederLen f = 26 := by decide

/-- Bus-number labels along the 26-bus per-feeder ordering
$\mathcal{N} = \{1, 15, 8, 11, 10, 3, 16, 17, 18, 19, 7, 12, 14, 6, 5, 20, 21, 22, 23, 24,
2, 9, 13, 25, 26, 27\}$. -/
def simbenchBusLabel : Fin 26 → ℕ :=
  ![1, 15, 8, 11, 10, 3, 16, 17, 18, 19, 7, 12, 14, 6, 5, 20, 21, 22, 23, 24,
    2, 9, 13, 25, 26, 27]

/-- 0-based bus indices in the 26-bus feeder ordering for the initial 8-inverter placement
$\mathcal{I}' = \{8, 11, 16, 17, 7, 20, 13, 27\}$. -/
def simbenchInitialPos : Fin 8 → Fin 26 := ![2, 3, 6, 7, 10, 15, 22, 25]

/-- Initial 8-inverter placement embedding $\mathcal{I}' = \{8, 11, 16, 17, 7, 20, 13, 27\}$ into
the 26-bus SimBench rural topology, encoded at 0-based feeder-ordered positions
`![2, 3, 6, 7, 10, 15, 22, 25]`. -/
def simbenchInitialInverters : Fin 8 ↪ Fin (∑ f : Fin 4, simbenchFeederLen f) :=
  ⟨fun a ↦ Fin.cast sum_simbenchFeederLen.symm (simbenchInitialPos a),
    (Fin.castOrderIso sum_simbenchFeederLen.symm).injective.comp
      (by decide : Function.Injective simbenchInitialPos)⟩

/-- 0-based bus indices in the 26-bus feeder ordering for the augmented 10-inverter placement
$\mathcal{I} = \mathcal{I}' \cup \{19, 23\}$. -/
def simbenchAugmentedPos : Fin 10 → Fin 26 := ![2, 3, 6, 7, 9, 10, 15, 18, 22, 25]

/-- Augmented 10-inverter placement embedding
$\mathcal{I} = \mathcal{I}' \cup \{19, 23\} = \{8, 11, 16, 17, 19, 7, 20, 23, 13, 27\}$ into the
26-bus SimBench rural topology, adding downstream inverters on Feeders 2 and 3 at 0-based positions
`9` (Bus 19) and `18` (Bus 23). -/
def simbenchAugmentedInverters : Fin 10 ↪ Fin (∑ f : Fin 4, simbenchFeederLen f) :=
  ⟨fun a ↦ Fin.cast sum_simbenchFeederLen.symm (simbenchAugmentedPos a),
    (Fin.castOrderIso sum_simbenchFeederLen.symm).injective.comp
      (by decide : Function.Injective simbenchAugmentedPos)⟩

/-- Verification of exact customer bus labels at the initial 8-inverter positions:
`{8, 11, 16, 17, 7, 20, 13, 27}`. -/
theorem simbenchInitialInverters_labels :
    (fun a ↦ simbenchBusLabel (Fin.cast sum_simbenchFeederLen (simbenchInitialInverters a))) =
      ![8, 11, 16, 17, 7, 20, 13, 27] := by
  ext a; change simbenchBusLabel (simbenchInitialPos a) = ![8, 11, 16, 17, 7, 20, 13, 27] a
  fin_cases a <;> decide

/-- Verification of exact customer bus labels at the augmented 10-inverter positions:
`{8, 11, 16, 17, 19, 7, 20, 23, 13, 27}`. -/
theorem simbenchAugmentedInverters_labels :
    (fun a ↦ simbenchBusLabel (Fin.cast sum_simbenchFeederLen (simbenchAugmentedInverters a))) =
      ![8, 11, 16, 17, 19, 7, 20, 23, 13, 27] := by
  ext a
  change simbenchBusLabel (simbenchAugmentedPos a) = ![8, 11, 16, 17, 19, 7, 20, 23, 13, 27] a
  fin_cases a <;> decide

private theorem lt_two_of_busFeeder_eq_zero {i : Fin (∑ f : Fin 4, simbenchFeederLen f)}
    (hi : busFeeder simbenchFeederLen i = 0) : i.val < 2 := by
  have h1 : i = finSigmaFinEquiv (feederIndexEquiv simbenchFeederLen i) :=
    (finSigmaFinEquiv.apply_symm_apply i).symm
  rcases hpair : feederIndexEquiv simbenchFeederLen i with ⟨f, k⟩
  have hf : f = 0 := by simpa [busFeeder, hpair] using hi
  subst hf; rw [h1, hpair, finSigmaFinEquiv_apply]
  simpa using (by simpa [simbenchFeederLen] using k.isLt : k.val < 2)

/-- Feeder 1 (`busFeeder simbenchFeederLen i = 0`, comprising Buses 1 and 15 at positions 0 and 1)
contains zero controllable inverters in `simbenchInitialInverters`. -/
theorem simbenchInitialInverters_feederOne_unactuated :
    ∀ i : Fin (∑ f : Fin 4, simbenchFeederLen f),
      busFeeder simbenchFeederLen i = 0 → i ∉ Set.range simbenchInitialInverters := by
  intro i hi ⟨a, ha⟩
  have hval : i.val = (simbenchInitialPos a).val := (congrArg Fin.val ha).symm
  have hlt := lt_two_of_busFeeder_eq_zero hi
  fin_cases a <;> simp [simbenchInitialPos] at hval <;> omega

/-- Feeder 1 also contains zero controllable inverters in `simbenchAugmentedInverters`. -/
theorem simbenchAugmentedInverters_feederOne_unactuated :
    ∀ i : Fin (∑ f : Fin 4, simbenchFeederLen f),
      busFeeder simbenchFeederLen i = 0 → i ∉ Set.range simbenchAugmentedInverters := by
  intro i hi ⟨a, ha⟩
  have hval : i.val = (simbenchAugmentedPos a).val := (congrArg Fin.val ha).symm
  have hlt := lt_two_of_busFeeder_eq_zero hi
  fin_cases a <;> simp [simbenchAugmentedPos] at hval <;> omega

/-- Every initial inverter in `simbenchInitialInverters` remains in the range of
`simbenchAugmentedInverters`, along with the two newly added downstream inverters at positions `9`
(Bus 19) and `18` (Bus 23). -/
theorem range_simbenchInitial_subset_augmented :
    Set.range simbenchInitialInverters ⊆ Set.range simbenchAugmentedInverters ∧
      Fin.cast sum_simbenchFeederLen.symm 9 ∈ Set.range simbenchAugmentedInverters ∧
      Fin.cast sum_simbenchFeederLen.symm 18 ∈ Set.range simbenchAugmentedInverters := by
  refine ⟨?_, ⟨4, rfl⟩, ⟨7, rfl⟩⟩; rintro i ⟨a, rfl⟩
  fin_cases a <;> (first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩)

private theorem abs_multiFeederSensitivity_simbench_const_le
    (i j : Fin (∑ f : Fin 4, simbenchFeederLen f)) :
    |multiFeederSensitivity simbenchFeederLen (fun _ _ ↦ (1 / 100 : ℝ)) (fun _ _ ↦ 0) i j| ≤
      2 * (10 : ℝ) * (1 / 100) := by
  let X_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ := fun _ _ ↦ 1 / 100
  let X'_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ := fun _ _ ↦ 0
  have hsigma : ∀ (f₁ f₂ : Fin 4) (a : Fin (simbenchFeederLen f₁))
      (b : Fin (simbenchFeederLen f₂)), |multiFeederSensitivity simbenchFeederLen X_f X'_f
        (finSigmaFinEquiv ⟨f₁, a⟩) (finSigmaFinEquiv ⟨f₂, b⟩)| ≤ 2 * (10 : ℝ) * (1 / 100) := by
    intro f₁ f₂ a b; by_cases hf : f₁ = f₂
    · subst hf; rw [multiFeederSensitivity_apply_same, sensitivityMatrix_apply]
      have hlen : simbenchFeederLen f₁ ≤ 10 := by fin_cases f₁ <;> decide
      have hcard : (Finset.Iic (min a b)).card ≤ 10 :=
        (Finset.card_le_univ _).trans (by simpa [Fintype.card_fin] using hlen)
      have hsum : ∑ k ∈ Finset.Iic (min a b), X_f f₁ k ≤ 10 * (1 / 100) := by
        simpa [X_f] using
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num : (0 : ℝ) ≤ 1 / 100)
      have hnn : 0 ≤ ∑ k ∈ Finset.Iic (min a b), X_f f₁ k :=
        Finset.sum_nonneg fun _ _ ↦ by norm_num [X_f]
      have hd : (if a = b then 2 * X'_f f₁ a else 0) = 0 := by split_ifs <;> simp [X'_f]
      rw [hd, sub_zero, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg hnn]; linarith
    · rw [multiFeederSensitivity_apply_ne simbenchFeederLen X_f X'_f hf, abs_zero]; norm_num
  rw [← finSigmaFinEquiv_busFeeder_busOffset simbenchFeederLen i,
    ← finSigmaFinEquiv_busFeeder_busOffset simbenchFeederLen j]; exact hsigma _ _ _ _

private theorem le_abs_multiFeederSensitivity_simbench_const_diag
    (i : Fin (∑ f : Fin 4, simbenchFeederLen f)) : (2 : ℝ) * (1 / 100) ≤
      |multiFeederSensitivity simbenchFeederLen (fun _ _ ↦ (1 / 100 : ℝ)) (fun _ _ ↦ 0) i i| := by
  let X_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ := fun _ _ ↦ 1 / 100
  let X'_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ := fun _ _ ↦ 0
  rw [← finSigmaFinEquiv_busFeeder_busOffset simbenchFeederLen i]
  change (2 : ℝ) * (1 / 100) ≤ |multiFeederSensitivity simbenchFeederLen X_f X'_f
    (finSigmaFinEquiv ⟨busFeeder simbenchFeederLen i, busOffset simbenchFeederLen i⟩)
    (finSigmaFinEquiv ⟨busFeeder simbenchFeederLen i, busOffset simbenchFeederLen i⟩)|
  rw [multiFeederSensitivity_apply_same, sensitivityMatrix_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, min_self]
  have hd : 2 * X'_f (busFeeder simbenchFeederLen i) (busOffset simbenchFeederLen i) = 0 := by
    simp [X'_f]
  have hge : (1 / 100 : ℝ) ≤ ∑ k ∈ Finset.Iic (busOffset simbenchFeederLen i),
      X_f (busFeeder simbenchFeederLen i) k := by
    simpa only [X_f] using Finset.single_le_sum (f := fun _ ↦ (1 / 100 : ℝ))
      (fun _ _ ↦ by norm_num) (Finset.mem_Iic.mpr le_rfl)
  rw [hd, sub_zero, abs_of_nonpos (by linarith)]; linarith

/-- Non-vacuity and all-bus certification theorem for the 26-bus, 4-feeder SimBench rural topology
under the initial 8-inverter sparse placement `simbenchInitialInverters` ($m = 8 < 26$) and the
strictly block-diagonal intra-feeder communication mask `sameFeederMask simbenchFeederLen
simbenchInitialInverters`:
there exist genuine multi-feeder line reactances $X_f > 0, X'_f \ge 0$, heterogeneous droop
parameters `IsSectorBoundedDroop` (dead-zone piecewise-affine curves), bounded feeder-head voltage
$y_0(t)$, bounded disturbances $\phi(t)$, a feasible point of `IsSparseSynthesisLPFeasible` with
inter-feeder communication forbidden, and closed-loop droop trajectories where
`sparse_synthesis_certificates_of_bounds` simultaneously certifies all 26 customer bus voltages
(including the completely unactuated Feeder 1 buses) while guaranteeing zero reactive injection at
all 18 unactuated buses. -/
theorem exists_simbench_sparse_nonvacuous :
    ∃ (X_f X'_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ)
      (τ_I : Fin 8 → ℝ) (K_I : Fin 8 → ℝ → ℝ) (d_I KBar_I rLo QMax αLo αHi : Fin 8 → ℝ)
      (φBar : Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ) (y₀ : ℝ → ℝ) (y₀Lo y₀Hi : ℝ)
      (U V G_I : Matrix (Fin 8) (Fin 8) ℝ)
      (A : Matrix (Fin (∑ f : Fin 4, simbenchFeederLen f)) (Fin 8) ℝ)
      (μ b : Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ) (r_z qPhi qY : Fin 8 → ℝ)
      (φ y_N q_g : ℝ → Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ)
      (z_I y_I q_I : ℝ → Fin 8 → ℝ),
      (∀ f k, 0 < X_f f k) ∧ (∀ f k, 0 ≤ X'_f f k) ∧
      (∀ a, 0 < τ_I a) ∧ (∀ a, 0 < rLo a) ∧
      IsSectorBoundedDroop K_I d_I KBar_I ∧
      IsFeederHeadBounded y₀ y₀Lo y₀Hi ∧
      (∃ a c : Fin 8, (a, c) ∉ sameFeederMask simbenchFeederLen simbenchInitialInverters) ∧
      IsSparseSynthesisLPFeasible simbenchInitialInverters
        (sameFeederMask simbenchFeederLen simbenchInitialInverters)
        (multiFeederSensitivity simbenchFeederLen X_f X'_f) d_I (z_I 0)
        φBar y₀Lo y₀Hi rLo QMax αLo αHi U V A μ b r_z qPhi qY ∧
      G_I = recoveredCoordMatrix U r_z ∧ G_I ≠ 0 ∧
      q_I = virtualCommand G_I z_I (affineFeedforward qPhi qY y₀) ∧
      (∀ t ≥ 0, q_g t = (selectionMatrix simbenchInitialInverters)ᵀ *ᵥ q_I t) ∧
      IsDroopTrajectory τ_I K_I y_I z_I ∧
      (∀ t ≥ 0, y_N t =
        voltageOutput (multiFeederSensitivity simbenchFeederLen X_f X'_f) (q_g t) (φ t) (y₀ t)) ∧
      (∀ t ≥ 0, y_I t = selectionMatrix simbenchInitialInverters *ᵥ y_N t) ∧
      (∀ a c : Fin 8,
        (a, c) ∉ sameFeederMask simbenchFeederLen simbenchInitialInverters → G_I a c = 0) ∧
      (∀ t ≥ 0, ∀ a : Fin 8, |z_I t a| ≤ r_z a) ∧
      (∀ t ≥ 0, ∀ a : Fin 8, |q_I t a| ≤ QMax a) ∧
      (∀ t ≥ 0, ∀ i : Fin (∑ f : Fin 4, simbenchFeederLen f),
        i ∉ Set.range simbenchInitialInverters → q_g t i = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin (∑ f : Fin 4, simbenchFeederLen f), |y_N t i| ≤ b i) := by
  let ι := simbenchInitialInverters; let M := sameFeederMask simbenchFeederLen ι
  let X_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ := fun _ _ ↦ 1 / 100
  let X'_f : (f : Fin 4) → Fin (simbenchFeederLen f) → ℝ := fun _ _ ↦ 0
  let H := multiFeederSensitivity simbenchFeederLen X_f X'_f
  have hX_pos : ∀ f k, 0 < X_f f k := fun _ _ ↦ by norm_num [X_f]
  have hH_posDef : (-H).PosDef :=
    negDef_multiFeederSensitivity simbenchFeederLen X_f X'_f hX_pos fun _ _ ↦ le_rfl
  let τ_I : Fin 8 → ℝ := fun _ ↦ 10
  let K_I : Fin 8 → ℝ → ℝ := fun _ ↦ piecewiseAffineDroop (-2) (-1) 1 2 (1 / 50)
  let d_I : Fin 8 → ℝ := fun _ ↦ 1 / 50; let KBar_I : Fin 8 → ℝ := fun _ ↦ 1 / 50
  let rLo : Fin 8 → ℝ := fun _ ↦ 1 / 10; let QMax : Fin 8 → ℝ := fun _ ↦ 5
  let αLo : Fin 8 → ℝ := fun _ ↦ 1 / 200; let αHi : Fin 8 → ℝ := fun _ ↦ 1 / 100
  let φBar : Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ := fun _ ↦ 1 / 100
  let y₀Lo : ℝ := -1 / 100; let y₀Hi : ℝ := 1 / 100
  let y₀ : ℝ → ℝ := fun t ↦ (1 / 100) * Real.exp (-t)
  let φ : ℝ → Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ := fun t _ ↦ (1 / 100) * Real.exp (-t)
  let z₀ : Fin 8 → ℝ := fun _ ↦ 0
  have hτ : ∀ a, 0 < τ_I a := fun _ ↦ by norm_num [τ_I]
  have hrLo : ∀ a, 0 < rLo a := fun _ ↦ by norm_num [rLo]
  have hαLo : ∀ a, 0 < αLo a := fun _ ↦ by norm_num [αLo]
  have hK : IsSectorBoundedDroop K_I d_I KBar_I :=
    (isSectorBoundedDroop_piecewiseAffineDroop_iff (yMin := fun _ ↦ -2) (yM := fun _ ↦ -1)
      (yN := fun _ ↦ 1) (yMax := fun _ ↦ 2) (KBar := KBar_I) (d := d_I)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)).mpr fun _ ↦ by norm_num [KBar_I, d_I]
  have hexp : ∀ t ≥ 0, (0 : ℝ) ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 := fun t ht ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hHead : IsFeederHeadBounded y₀ y₀Lo y₀Hi := isFeederHeadBounded_iff.mpr
    ⟨by norm_num [y₀Lo, y₀Hi], fun t ht ↦ by
      have h := hexp t ht; dsimp only [y₀, y₀Lo, y₀Hi]; exact ⟨by linarith, by linarith⟩⟩
  have hφBar : ∀ i, 0 ≤ φBar i := fun _ ↦ by norm_num [φBar]
  have hφ : ∀ t ≥ 0, ∀ i, φ t i ∈ Set.Icc (-φBar i) (φBar i) := fun t ht _ ↦ by
    have h := hexp t ht; dsimp only [φ, φBar]; exact ⟨by linarith, by linarith⟩
  let R₀ : ℝ := 1 / 5; let γ : Fin 8 → ℝ := fun c ↦ αLo c / |H (ι c) (ι c)|
  have hH_diag : ∀ c, H (ι c) (ι c) < 0 := fun c ↦ by
    simpa only [sparseActuatedSensitivity_apply] using
      sparseActuatedSensitivity_diag_neg_of_posDef hH_posDef ι c
  have hH_abs_pos : ∀ c, 0 < |H (ι c) (ι c)| := fun c ↦ abs_pos.mpr (hH_diag c).ne
  have hγ_pos : ∀ c, 0 < γ c := fun c ↦ div_pos (hαLo c) (hH_abs_pos c)
  let r_z : Fin 8 → ℝ := fun _ ↦ R₀; let U := Matrix.diagonal (fun c ↦ γ c * R₀)
  let A : Matrix (Fin (∑ f : Fin 4, simbenchFeederLen f)) (Fin 8) ℝ :=
    fun i c ↦ |(sparseFullSensitivity H ι * U) i c|
  let μ : Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ := fun _ ↦ 1 / 50
  let b : Fin (∑ f : Fin 4, simbenchFeederLen f) → ℝ := fun i ↦ (∑ c : Fin 8, A i c) + μ i
  have hU_nn : ∀ a c, 0 ≤ U a c := fun a c ↦ by
    dsimp only [U]; by_cases hac : a = c
    · subst hac; rw [Matrix.diagonal_apply_eq]; exact mul_nonneg (hγ_pos a).le (by norm_num [R₀])
    · rw [Matrix.diagonal_apply_ne _ hac]
  have hA_le : ∀ i c, A i c ≤ 1 / 100 := fun i c ↦ by
    have hHU : (sparseFullSensitivity H ι * U) i c = H i (ι c) * (γ c * R₀) := by
      dsimp only [U]; rw [Matrix.mul_diagonal, sparseFullSensitivity_apply]
    have hdiv : |H i (ι c)| / |H (ι c) (ι c)| ≤ 10 := by
      rw [div_le_iff₀ (hH_abs_pos c)]
      linarith [abs_multiFeederSensitivity_simbench_const_le i (ι c),
        le_abs_multiFeederSensitivity_simbench_const_diag (ι c)]
    have hmul := mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ (1 / 200) * (1 / 5))
    dsimp only [A]; rw [hHU, abs_mul, abs_mul, abs_of_pos (hγ_pos c),
      abs_of_nonneg (by norm_num [R₀] : 0 ≤ R₀)]
    have hrew : |H i (ι c)| * (γ c * R₀) =
        (|H i (ι c)| / |H (ι c) (ι c)|) * ((1 / 200 : ℝ) * (1 / 5)) := by
      dsimp only [γ, αLo, R₀]; ring
    linarith
  have hb_le : ∀ i, b i ≤ 1 / 10 := fun i ↦ by
    have hsum : ∑ c : Fin 8, A i c ≤ 8 * (1 / 100 : ℝ) := by
      simpa using Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Fin 8))) ↦ hA_le i c
    dsimp only [b, μ]; linarith
  have hFeas : IsSparseSynthesisLPFeasible ι M H d_I z₀ φBar y₀Lo y₀Hi rLo QMax αLo αHi
      U U A μ b r_z 0 0 := by
    rw [isSparseSynthesisLPFeasible_iff]
    refine ⟨fun a c hac ↦ Matrix.diagonal_apply_ne _ fun h ↦ hac (h ▸ diag_mem_sameFeederMask
        simbenchFeederLen ι a), fun _ _ ↦ ⟨abs_nonneg _, neg_abs_le _, le_abs_self _⟩,
      fun a c ↦ ⟨hU_nn a c, by linarith [hU_nn a c], le_rfl⟩, ?_, fun _ ↦ le_rfl, ?_, ?_, ?_,
      fun _ ↦ ⟨by norm_num [μ], add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (by norm_num [μ])⟩, fun _ ↦ by norm_num [r_z, R₀]⟩
    · intro y₀' hy₀' i
      have hmv0 : (sparseFullSensitivity H ι *ᵥ ((0 : Fin 8 → ℝ) + y₀' • (0 : Fin 8 → ℝ))) i = 0 :=
        by simp
      have hy0_bd : -1 / 100 ≤ y₀' ∧ y₀' ≤ 1 / 100 := by
        rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
        · norm_num [y₀Lo]
        · rw [Set.mem_singleton_iff.mp hs]; norm_num [y₀Hi]
      rw [hmv0, add_zero]; dsimp only [μ, φBar]; exact ⟨by linarith, by linarith⟩
    · intro a; have hbi := hb_le (ι a)
      exact ⟨by norm_num [z₀, r_z, R₀], by dsimp only [d_I, r_z, R₀]; linarith,
        by norm_num [rLo, r_z, R₀]⟩
    · intro _ _ a
      have hVsum : ∑ c, U a c = γ a * R₀ := (Finset.sum_eq_single a
        (fun c _ hca ↦ Matrix.diagonal_apply_ne _ hca.symm) fun ha ↦
          absurd (Finset.mem_univ a) ha).trans (Matrix.diagonal_apply_eq _ a)
      have hdiv : γ a ≤ 1 / 4 := by
        dsimp only [γ, αLo]; rw [div_le_iff₀ (hH_abs_pos a)]
        linarith [le_abs_multiFeederSensitivity_simbench_const_diag (ι a)]
      have h5 : γ a * R₀ ≤ QMax a := (mul_le_mul_of_nonneg_right hdiv (by norm_num [R₀])).trans
        (by dsimp only [R₀, QMax]; norm_num)
      rw [hVsum]; simp only [Pi.zero_apply, mul_zero, add_zero]
      exact ⟨neg_add_le_iff_le_add.mpr (by simpa using h5), sub_nonneg.mpr h5⟩
    · intro a
      have hdiag : (sparseActuatedSensitivity H ι * U) a a = -αLo a * R₀ := by
        rw [Matrix.mul_diagonal, sparseActuatedSensitivity_apply]
        dsimp only [γ]; rw [abs_of_neg (hH_diag a)]; field_simp [(hH_diag a).ne]
      rw [hdiag]; dsimp only [r_z, αLo, αHi, R₀]; exact ⟨by linarith, le_rfl⟩
  let G_I := recoveredCoordMatrix U r_z; let z_I : ℝ → Fin 8 → ℝ := fun _ _ ↦ 0
  let q_I := virtualCommand G_I z_I (affineFeedforward 0 0 y₀)
  let q_g := fun t ↦ (selectionMatrix ι)ᵀ *ᵥ q_I t
  let y_N := fun t ↦ voltageOutput H (q_g t) (φ t) (y₀ t)
  let y_I := fun t ↦ selectionMatrix ι *ᵥ y_N t
  have hG_ne : G_I ≠ 0 :=
    recoveredCoordMatrix_ne_zero_of_isDiagShaped (hFeas.isPosRadii hrLo) hαLo hFeas.isDiagShaped
  have hMaskWitness : ∃ a c : Fin 8, (a, c) ∉ M := by
    have hbus : ∀ (a : Fin 8) (f : Fin 4) (k : Fin (simbenchFeederLen f)),
        (finSigmaFinEquiv ⟨f, k⟩).val = (ι a).val → busFeeder simbenchFeederLen (ι a) = f := by
      intro a f k hval; change (finSigmaFinEquiv.symm (ι a)).1 = f
      rw [Fin.ext hval.symm, finSigmaFinEquiv.symm_apply_apply]
    refine ⟨0, 4, ?_⟩; rw [mem_sameFeederMask_iff,
      hbus 0 1 ⟨0, by decide⟩ (by rw [finSigmaFinEquiv_apply]; rfl),
      hbus 4 2 ⟨0, by decide⟩ (by rw [finSigmaFinEquiv_apply]; rfl)]; decide
  have hTraj : IsDroopTrajectory τ_I K_I y_I z_I := by
    rw [isDroopTrajectory_iff]; intro t ht a
    have hqI0 : q_I t = 0 := by
      simp [q_I, virtualCommand_eq, affineFeedforward_eq, show z_I t = 0 from rfl]
    have hyI_val : y_I t a = φ t (ι a) + y₀ t := by simp [y_I, y_N, voltageOutput_apply, q_g, hqI0]
    have hyI_bd : -1 / 50 ≤ y_I t a ∧ y_I t a ≤ 1 / 50 := by
      rw [hyI_val]; have hφt := hφ t ht (ι a); have hy0t := hHead.mem_Icc ht
      dsimp only [φBar, y₀Lo, y₀Hi] at hφt hy0t
      exact ⟨by linarith [hφt.1, hy0t.1], by linarith [hφt.2, hy0t.2]⟩
    have hK0 : K_I a (y_I t a) = 0 := by
      dsimp only [K_I]; rw [piecewiseAffineDroop_apply]
      simp [show ¬(y_I t a ≤ -2) by linarith [hyI_bd.1],
        show ¬(y_I t a ≤ -1) by linarith [hyI_bd.1], show y_I t a ≤ 1 by linarith [hyI_bd.2]]
    simpa [z_I, hK0] using hasDerivAt_const t (0 : ℝ)
  have hCert := sparse_synthesis_certificates_of_bounds ι hτ hrLo hK hHead hφBar hφ hFeas rfl rfl
    (fun _ _ ↦ rfl) hTraj (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨X_f, X'_f, τ_I, K_I, d_I, KBar_I, rLo, QMax, αLo, αHi, φBar, y₀, y₀Lo, y₀Hi, U, U, G_I,
    A, μ, b, r_z, 0, 0, φ, y_N, q_g, z_I, y_I, q_I, hX_pos, fun _ _ ↦ le_rfl, hτ, hrLo, hK, hHead,
    hMaskWitness, hFeas, rfl, hG_ne, rfl, fun _ _ ↦ rfl, hTraj, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    hCert.1, hCert.2.1, hCert.2.2.1, hCert.2.2.2.1, hCert.2.2.2.2⟩

end MultiFeederAndSimBench

end Papers.arxiv_2608_11141
