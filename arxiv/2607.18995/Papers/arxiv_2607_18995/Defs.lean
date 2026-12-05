module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Cover
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Shared Definitions for Augmented Onsager Continua and 1-D Spin Chains

Core carriers, operators, and algebraic invariants for the three-part series
`arXiv:2607.18995v1` on topological multi-field instabilities in continua:

1. **Onsager-Casimir operator decomposition**: decomposition of a real channel-space constitutive
   matrix $\mathsf{A} = \mathsf{D} + \mathsf{L}$ into its symmetric dissipative block
   $\mathsf{D} = \frac{1}{2}(\mathsf{A} + \mathsf{A}^T)$ and skew-symmetric conservative block
   $\mathsf{L} = \frac{1}{2}(\mathsf{A} - \mathsf{A}^T)$, together with entropy production and
   work-free coupling identities.
2. **Hasse lattice of channel subsets**: partially ordered set $\mathcal{H}_N$ of nonempty subsets
   of $\mathrm{Fin}\,N$, node level, covering edges, principal subsystem restrictions, parity
   classes (Stable vs. Gateway layers), and micro/meso/macro scale partition.
3. **Skew-symmetric tridiagonal chains and VMC triad**: non-uniform and uniform Toeplitz
   skew-symmetric chain matrices, three-channel VMC contact matrices, normalized null-mode
   vectors, $\mathfrak{so}(3)$ axial hat representation, axial boundary forcing, boundary-work
   injection rate, and four-channel shifted orbit center.
4. **Gateway numbers and 2-D reduced transient amplification**: basis-invariant Gateway number
   $\mathcal{G}_{\mathrm{inv}} = \|\mathsf{D}^{-1/2}\mathsf{L}\mathsf{D}^{-1/2}\|_2^2$, extreme
   eigenvalue bounds, effective $2 \times 2$ non-normal operator $\mathsf{A}_{\mathrm{eff}}$, and
   anisotropic and isotropic closed-form transient peak functions.

## Main declarations

* `Papers.«arxiv-2607.18995».symmBlock`, `Papers.«arxiv-2607.18995».skewBlock`
* `Papers.«arxiv-2607.18995».HasseNode`, `Papers.«arxiv-2607.18995».hasseLevel`,
  `Papers.«arxiv-2607.18995».hasseEdge`, `Papers.«arxiv-2607.18995».HasseScale`
* `Papers.«arxiv-2607.18995».skewChain`, `Papers.«arxiv-2607.18995».uniformSkewChain`,
  `Papers.«arxiv-2607.18995».vmcSkewFull`, `Papers.«arxiv-2607.18995».vmcContactMatrix`,
  `Papers.«arxiv-2607.18995».vmcNullVec`, `Papers.«arxiv-2607.18995».so3Hat`
* `Papers.«arxiv-2607.18995».gatewayNumberInv`, `Papers.«arxiv-2607.18995».gatewayNumberBound`,
  `Papers.«arxiv-2607.18995».effOp2D`, `Papers.«arxiv-2607.18995».transientPeakGeneral`,
  `Papers.«arxiv-2607.18995».transientPeakIso`

## Source correspondence

* `Paper1_Foundations.tex` (`arXiv:2607.18995v1`): `\label{sec:framework}`, `\label{def:hasse}`,
  `\label{def:Ginv}`, `\label{eq:G_inv_def}`, `\label{eq:2D_reduced}`, `\label{eq:M_isotropic}`,
  `\label{def:scales}`.
* `Paper1_Foundations_Supplement.tex` (`arXiv:2607.18995v1`): `\label{eq:gateway_number}`,
  `\label{eq:M_general}`.
* `Paper2_Analytical1D.tex` (`arXiv:2607.18995v1`): `\label{eq:DL_decomp}`,
  `\label{eq:L3contact}`, `\label{eq:null_vector}`, `\label{eq:omega_so3}`,
  `\label{eq:coupling_vector}`, `\label{eq:boundary_forcing}`,
  `\label{eq:boundary_coupling_proof}`.
* `Paper2_Analytical_Supplement.tex` (`arXiv:2607.18995v1`): Sections S5--S8 (`N = 3` and `N = 4`
  chain matrices and equilibrium center).

## Formalization notes

See `README.md#formalization-notes` for formalization notes on downstream modules. All
definitions in this module match the compiled source verbatim.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix

/-! ### 1. Onsager-Casimir Decomposition -/

section OnsagerDecomposition

variable {n : Type*}

/-- Symmetric dissipative block $\mathsf{D} = \frac{1}{2}(\mathsf{A} + \mathsf{A}^T)$ of a real
constitutive channel matrix $\mathsf{A}$. -/
noncomputable def symmBlock (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (2⁻¹ : ℝ) • (A + Aᵀ)

theorem symmBlock_def (A : Matrix n n ℝ) :
    symmBlock A = (2⁻¹ : ℝ) • (A + Aᵀ) := by rfl

@[simp]
theorem symmBlock_apply (A : Matrix n n ℝ) (i j : n) :
    symmBlock A i j = (2⁻¹ : ℝ) * (A i j + A j i) := by
  simp [symmBlock]

/-- Skew-symmetric conservative (Casimir) block
$\mathsf{L} = \frac{1}{2}(\mathsf{A} - \mathsf{A}^T)$ of a real constitutive channel matrix
$\mathsf{A}$. -/
noncomputable def skewBlock (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (2⁻¹ : ℝ) • (A - Aᵀ)

theorem skewBlock_def (A : Matrix n n ℝ) :
    skewBlock A = (2⁻¹ : ℝ) • (A - Aᵀ) := by rfl

@[simp]
theorem skewBlock_apply (A : Matrix n n ℝ) (i j : n) :
    skewBlock A i j = (2⁻¹ : ℝ) * (A i j - A j i) := by
  simp [skewBlock]

/-- Every real square matrix decomposes into its symmetric dissipative block plus its
skew-symmetric conservative block: $\mathsf{D} + \mathsf{L} = \mathsf{A}$. -/
@[simp]
theorem symmBlock_add_skewBlock (A : Matrix n n ℝ) :
    symmBlock A + skewBlock A = A := by
  ext i j
  change symmBlock A i j + skewBlock A i j = A i j
  simp only [symmBlock_apply, skewBlock_apply]
  ring

/-- The dissipative block $\mathsf{D} = \frac{1}{2}(\mathsf{A} + \mathsf{A}^T)$ is symmetric. -/
theorem isSymm_symmBlock (A : Matrix n n ℝ) : (symmBlock A).IsSymm := by
  ext i j
  simp only [transpose_apply, symmBlock_apply]
  ring

@[simp]
theorem transpose_symmBlock (A : Matrix n n ℝ) : (symmBlock A)ᵀ = symmBlock A :=
  isSymm_symmBlock A

/-- The conservative block $\mathsf{L} = \frac{1}{2}(\mathsf{A} - \mathsf{A}^T)$ is
skew-symmetric: $\mathsf{L}^T = -\mathsf{L}$. -/
@[simp]
theorem transpose_skewBlock (A : Matrix n n ℝ) : (skewBlock A)ᵀ = -skewBlock A := by
  ext i j
  change skewBlock A j i = -(skewBlock A i j)
  simp only [skewBlock_apply]
  ring

/-- The conservative block $\mathsf{L}$ is alternating (skew-symmetric with zero diagonal). -/
theorem isAlternating_skewBlock (A : Matrix n n ℝ) : (skewBlock A).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨transpose_skewBlock A, fun i ↦ ?_⟩
  simp

@[simp]
theorem symmBlock_eq_self_of_isSymm {D : Matrix n n ℝ} (hD : D.IsSymm) :
    symmBlock D = D := by
  have hDT : Dᵀ = D := hD
  ext i j
  have hij : D j i = D i j := congr_fun (congr_fun hDT i) j
  simp only [symmBlock_apply, hij]
  ring

@[simp]
theorem skewBlock_eq_zero_of_isSymm {D : Matrix n n ℝ} (hD : D.IsSymm) :
    skewBlock D = 0 := by
  have hDT : Dᵀ = D := hD
  simp [skewBlock, hDT]

@[simp]
theorem symmBlock_eq_zero_of_skew {L : Matrix n n ℝ} (hL : Lᵀ = -L) :
    symmBlock L = 0 := by
  simp [symmBlock, hL]

@[simp]
theorem skewBlock_eq_self_of_skew {L : Matrix n n ℝ} (hL : Lᵀ = -L) :
    skewBlock L = L := by
  ext i j
  have hij : L j i = -L i j := by
    change Lᵀ i j = (-L) i j
    rw [hL]
  simp only [skewBlock_apply, hij]
  ring

/-- Uniqueness of the Onsager-Casimir decomposition: if $\mathsf{A} = \mathsf{D} + \mathsf{L}$
with $\mathsf{D}$ symmetric and $\mathsf{L}$ skew-symmetric, then
$\mathsf{D} = \mathrm{symmBlock}\,\mathsf{A}$ and $\mathsf{L} = \mathrm{skewBlock}\,\mathsf{A}$. -/
theorem eq_symmBlock_and_skewBlock_of_add {A D L : Matrix n n ℝ}
    (hA : A = D + L) (hD : D.IsSymm) (hL : Lᵀ = -L) :
    D = symmBlock A ∧ L = skewBlock A := by
  subst hA
  have hDT : Dᵀ = D := hD
  constructor
  · ext i j
    have hd : D j i = D i j := congr_fun (congr_fun hDT i) j
    have hl : L j i = -L i j := by
      change Lᵀ i j = (-L) i j
      rw [hL]
    change D i j = (2⁻¹ : ℝ) * ((D i j + L i j) + (D j i + L j i))
    rw [hd, hl]
    ring
  · ext i j
    have hd : D j i = D i j := congr_fun (congr_fun hDT i) j
    have hl : L j i = -L i j := by
      change Lᵀ i j = (-L) i j
      rw [hL]
    change L i j = (2⁻¹ : ℝ) * ((D i j + L i j) - (D j i + L j i))
    rw [hd, hl]
    ring

/-- Local irreversible entropy production rate
$\sigma_{\mathrm{irr}}(\mathbf{X}) = \mathbf{X}^T \mathsf{A} \mathbf{X}$ associated with a
constitutive matrix $\mathsf{A}$ and thermodynamic force vector $\mathbf{X}$. -/
def entropyProd [Fintype n] (A : Matrix n n ℝ) (X : n → ℝ) : ℝ :=
  dotProduct X (A *ᵥ X)

theorem entropyProd_def [Fintype n] (A : Matrix n n ℝ) (X : n → ℝ) :
    entropyProd A X = dotProduct X (A *ᵥ X) := by rfl

@[simp]
theorem entropyProd_apply [Fintype n] (A : Matrix n n ℝ) (X : n → ℝ) :
    entropyProd A X = dotProduct X (A *ᵥ X) := by rfl

/-- Work-free property of any real skew-symmetric matrix: $\mathbf{X}^T \mathsf{L} \mathbf{X} = 0$
identically for every vector $\mathbf{X}$. -/
theorem dotProduct_mulVec_self_eq_zero_of_skew [Fintype n] {L : Matrix n n ℝ}
    (hL : Lᵀ = -L) (X : n → ℝ) :
    dotProduct X (L *ᵥ X) = 0 := by
  have h1 : dotProduct X (L *ᵥ X) = dotProduct (Lᵀ *ᵥ X) X := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [hL, neg_mulVec, neg_dotProduct, dotProduct_comm (L *ᵥ X) X] at h1
  linarith

/-- The conservative block $\mathsf{L}$ drops out of stationary quadratic power/entropy production:
$\mathbf{X}^T (\mathsf{D} + \mathsf{L}) \mathbf{X} = \mathbf{X}^T \mathsf{D} \mathbf{X}$. -/
theorem entropyProd_eq_symmBlock [Fintype n] (A : Matrix n n ℝ) (X : n → ℝ) :
    entropyProd A X = dotProduct X (symmBlock A *ᵥ X) := by
  conv_lhs => rw [← symmBlock_add_skewBlock A]
  simp only [entropyProd_apply, add_mulVec, dotProduct_add]
  rw [dotProduct_mulVec_self_eq_zero_of_skew (transpose_skewBlock A), add_zero]

/-- Nonnegativity of local entropy production when the symmetric dissipative block is positive
semidefinite. -/
theorem entropyProd_nonneg [Fintype n] {A : Matrix n n ℝ}
    (hD : (symmBlock A).PosSemidef) (X : n → ℝ) :
    0 ≤ entropyProd A X := by
  rw [entropyProd_eq_symmBlock]
  simpa using hD.re_dotProduct_nonneg X

end OnsagerDecomposition

/-! ### 2. Hasse Lattice of Channel Subsets and Scale Hierarchy -/

/-- Node of the Hasse poset $\mathcal{H}_N$ (`\label{def:hasse}`): a nonempty subset
$\sigma \subseteq \{0, \dots, N-1\}$ of active thermodynamic channels, ordered by inclusion. -/
abbrev HasseNode (N : ℕ) : Type :=
  {σ : Finset (Fin N) // σ.Nonempty}

/-- Level $|\sigma|$ of a node $\sigma \in \mathcal{H}_N$, defined as its channel cardinality. -/
def hasseLevel {N : ℕ} (σ : HasseNode N) : ℕ :=
  σ.1.card

theorem hasseLevel_def {N : ℕ} (σ : HasseNode N) :
    hasseLevel σ = σ.1.card := by rfl

@[simp]
theorem hasseLevel_mk {N : ℕ} (σ : Finset (Fin N)) (hσ : σ.Nonempty) :
    hasseLevel ⟨σ, hσ⟩ = σ.card := by rfl

/-- Directed covering edge in the Hasse diagram $\mathcal{H}_N$ (`\label{def:hasse}`):
$\sigma \subset \tau$ with $|\tau| = |\sigma| + 1$. -/
def hasseEdge {N : ℕ} (σ τ : HasseNode N) : Prop :=
  σ.1 ⊂ τ.1 ∧ τ.1.card = σ.1.card + 1

theorem hasseEdge_def {N : ℕ} (σ τ : HasseNode N) :
    hasseEdge σ τ = (σ.1 ⊂ τ.1 ∧ τ.1.card = σ.1.card + 1) := by rfl

@[simp]
theorem hasseEdge_iff {N : ℕ} {σ τ : HasseNode N} :
    hasseEdge σ τ ↔ σ.1 ⊂ τ.1 ∧ τ.1.card = σ.1.card + 1 := by rfl

/-- Principal restriction $\mathsf{A}_\sigma$ of an $N$-channel operator $\mathsf{A}$ to the
active channel subset $\sigma \in \mathcal{H}_N$. -/
def subOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : HasseNode N) :
    Matrix σ.1 σ.1 ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem subOp_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : HasseNode N) :
    subOp A σ = A.submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem subOp_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : HasseNode N)
    (i j : σ.1) :
    subOp A σ i j = A i.1 j.1 := by rfl

@[simp]
theorem symmBlock_subOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : HasseNode N) :
    symmBlock (subOp A σ) = subOp (symmBlock A) σ := by
  ext i j
  simp

@[simp]
theorem skewBlock_subOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : HasseNode N) :
    skewBlock (subOp A σ) = subOp (skewBlock A) σ := by
  ext i j
  simp

/-- Even-cardinality Hasse levels ($m \ge 2$ even) form Stable Layers. -/
def IsStableLayerLevel (m : ℕ) : Prop :=
  m ≠ 0 ∧ Even m

theorem isStableLayerLevel_def (m : ℕ) :
    IsStableLayerLevel m = (m ≠ 0 ∧ Even m) := by rfl

@[simp]
theorem isStableLayerLevel_iff {m : ℕ} :
    IsStableLayerLevel m ↔ m ≠ 0 ∧ Even m := by rfl

/-- Odd-cardinality Hasse levels ($m$ odd) form Gateway Layers (with $m = 1$ an uncoupled
singleton and $m \ge 3$ a multi-channel Gateway). -/
def IsGatewayLayerLevel (m : ℕ) : Prop :=
  Odd m

theorem isGatewayLayerLevel_def (m : ℕ) :
    IsGatewayLayerLevel m = Odd m := by rfl

@[simp]
theorem isGatewayLayerLevel_iff {m : ℕ} :
    IsGatewayLayerLevel m ↔ Odd m := by rfl

/-- Physical scale classification of Hasse lattice levels (`\label{def:scales}`):
Micro ($|\sigma| \in \{1, 2\}$), Meso ($|\sigma| \in \{3, 4\}$), and Macro ($|\sigma| \ge 5$). -/
inductive HasseScale : Type
  /-- Micro scale: single channels and pairwise Stable Layers ($|\sigma| \in \{1, 2\}$). -/
  | microScale : HasseScale
  /-- Meso scale: three-channel Gateways and four-channel reservoirs ($|\sigma| \in \{3, 4\}$). -/
  | mesoScale : HasseScale
  /-- Macro scale: five-or-more-channel collective hierarchy ($|\sigma| \ge 5$). -/
  | macroScale : HasseScale
  deriving DecidableEq, Repr

/-- Scale class assigned to a Hasse node $\sigma \in \mathcal{H}_N$ according to $|\sigma|$. -/
def hasseScaleOf {N : ℕ} (σ : HasseNode N) : HasseScale :=
  if hasseLevel σ ≤ 2 then HasseScale.microScale
  else if hasseLevel σ ≤ 4 then HasseScale.mesoScale
  else HasseScale.macroScale

theorem hasseScaleOf_def {N : ℕ} (σ : HasseNode N) :
    hasseScaleOf σ =
      if hasseLevel σ ≤ 2 then HasseScale.microScale
      else if hasseLevel σ ≤ 4 then HasseScale.mesoScale
      else HasseScale.macroScale := by rfl

/-! ### 3. Tridiagonal Skew-Symmetric Chains, VMC Triad, and Spin Representation -/

/-- General nearest-neighbour skew-symmetric tridiagonal chain $\mathsf{L}_N(\gamma)$ of size
$N \times N$ with superdiagonal couplings $\gamma_0, \dots, \gamma_{N-2}$ and subdiagonal
entries $-\gamma_0, \dots, -\gamma_{N-2}$. -/
def skewChain (N : ℕ) (γ : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.tridiagonalMatrix (fun k ↦ -γ k) (fun _ ↦ 0) γ N

theorem skewChain_def (N : ℕ) (γ : ℕ → ℝ) :
    skewChain N γ = Matrix.tridiagonalMatrix (fun k ↦ -γ k) (fun _ ↦ 0) γ N := by rfl

@[simp]
theorem skewChain_apply (N : ℕ) (γ : ℕ → ℝ) (i j : Fin N) :
    skewChain N γ i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then γ i
      else if (i : ℕ) = (j : ℕ) + 1 then -γ j
      else 0 := by
  simp [skewChain, Matrix.tridiagonalMatrix_apply]

@[simp]
theorem transpose_skewChain (N : ℕ) (γ : ℕ → ℝ) :
    (skewChain N γ)ᵀ = -skewChain N γ := by
  ext i j
  change skewChain N γ j i = -(skewChain N γ i j)
  rw [skewChain_apply, skewChain_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | omega | ring

theorem isAlternating_skewChain (N : ℕ) (γ : ℕ → ℝ) :
    (skewChain N γ).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  exact ⟨transpose_skewChain N γ, fun i ↦ by simp⟩

/-- Uniform Toeplitz skew-symmetric tridiagonal chain $\mathsf{L}_N(\gamma)$ with constant
nearest-neighbour coupling $\gamma \in \mathbb{R}$. -/
def uniformSkewChain (N : ℕ) (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  skewChain N (fun _ ↦ γ)

theorem uniformSkewChain_def (N : ℕ) (γ : ℝ) :
    uniformSkewChain N γ = skewChain N (fun _ ↦ γ) := by rfl

@[simp]
theorem uniformSkewChain_apply (N : ℕ) (γ : ℝ) (i j : Fin N) :
    uniformSkewChain N γ i j =
      if (i : ℕ) = j then 0
      else if (i : ℕ) + 1 = j then γ
      else if (i : ℕ) = (j : ℕ) + 1 then -γ
      else 0 := by
  simp [uniformSkewChain]

@[simp]
theorem transpose_uniformSkewChain (N : ℕ) (γ : ℝ) :
    (uniformSkewChain N γ)ᵀ = -uniformSkewChain N γ :=
  transpose_skewChain N (fun _ ↦ γ)

/-- General $3 \times 3$ skew-symmetric Volumetric-Mechanical-Configurational (VMC) operator
allowing an optional direct $V$-$C$ chord coupling $L_{VC}$. -/
def vmcSkewFull (lVM lMC lVC : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, lVM, lVC], ![-lVM, 0, lMC], ![-lVC, -lMC, 0]]

theorem vmcSkewFull_def (lVM lMC lVC : ℝ) :
    vmcSkewFull lVM lMC lVC =
      Matrix.of ![![0, lVM, lVC], ![-lVM, 0, lMC], ![-lVC, -lMC, 0]] := by rfl

@[simp]
theorem transpose_vmcSkewFull (lVM lMC lVC : ℝ) :
    (vmcSkewFull lVM lMC lVC)ᵀ = -vmcSkewFull lVM lMC lVC := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vmcSkewFull]

/-- Contact-scale three-channel VMC Gateway matrix (`\label{eq:L3contact}`) with kinematic
shielding $L_{VC} = 0$, having off-diagonal entries $L_{VM}$ and $L_{MC}$. -/
def vmcContactMatrix (lVM lMC : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vmcSkewFull lVM lMC 0

theorem vmcContactMatrix_def (lVM lMC : ℝ) :
    vmcContactMatrix lVM lMC = vmcSkewFull lVM lMC 0 := by rfl

@[simp]
theorem transpose_vmcContactMatrix (lVM lMC : ℝ) :
    (vmcContactMatrix lVM lMC)ᵀ = -vmcContactMatrix lVM lMC :=
  transpose_vmcSkewFull lVM lMC 0

/-- Normalized VMC null-mode vector (`\label{eq:null_vector}`):
$\mathbf{v}_0 = (L_{MC}, 0, L_{VM})^T / \sqrt{L_{VM}^2 + L_{MC}^2}$. -/
noncomputable def vmcNullVec (lVM lMC : ℝ) : Fin 3 → ℝ :=
  let ω := Real.sqrt (lVM ^ 2 + lMC ^ 2)
  ![lMC / ω, 0, lVM / ω]

theorem vmcNullVec_def (lVM lMC : ℝ) :
    vmcNullVec lVM lMC =
      ![lMC / Real.sqrt (lVM ^ 2 + lMC ^ 2), 0, lVM / Real.sqrt (lVM ^ 2 + lMC ^ 2)] := by rfl

@[simp]
theorem vmcNullVec_zero (lVM lMC : ℝ) :
    vmcNullVec lVM lMC 0 = lMC / Real.sqrt (lVM ^ 2 + lMC ^ 2) := by rfl

@[simp]
theorem vmcNullVec_one (lVM lMC : ℝ) :
    vmcNullVec lVM lMC 1 = 0 := by rfl

@[simp]
theorem vmcNullVec_two (lVM lMC : ℝ) :
    vmcNullVec lVM lMC 2 = lVM / Real.sqrt (lVM ^ 2 + lMC ^ 2) := by rfl

/-- Standard $\mathfrak{so}(3)$ hat map (`\label{eq:omega_so3}`) associating to an axial vector
$\boldsymbol\omega = (\omega_1, \omega_2, \omega_3)^T \in \mathbb{R}^3$ the skew-symmetric matrix
$\mathsf{L}(\boldsymbol\omega)$ with $\mathsf{L}(\boldsymbol\omega)\mathbf{q} =
\boldsymbol\omega \times \mathbf{q}$. -/
def so3Hat (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -ω 2, ω 1], ![ω 2, 0, -ω 0], ![-ω 1, ω 0, 0]]

theorem so3Hat_def (ω : Fin 3 → ℝ) :
    so3Hat ω = Matrix.of ![![0, -ω 2, ω 1], ![ω 2, 0, -ω 0], ![-ω 1, ω 0, 0]] := by rfl

@[simp]
theorem transpose_so3Hat (ω : Fin 3 → ℝ) :
    (so3Hat ω)ᵀ = -so3Hat ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Hat]

/-- Coupling axial vector $\boldsymbol\omega = (L_{Ms}, 0, L_{VM})^T$ in the $(V, M, s)$ spin
representation (`\label{eq:coupling_vector}`). -/
def vmcCouplingVec (lVM lMs : ℝ) : Fin 3 → ℝ :=
  ![lMs, 0, lVM]

theorem vmcCouplingVec_def (lVM lMs : ℝ) :
    vmcCouplingVec lVM lMs = ![lMs, 0, lVM] := by rfl

@[simp]
theorem vmcCouplingVec_zero (lVM lMs : ℝ) : vmcCouplingVec lVM lMs 0 = lMs := by rfl

@[simp]
theorem vmcCouplingVec_one (lVM lMs : ℝ) : vmcCouplingVec lVM lMs 1 = 0 := by rfl

@[simp]
theorem vmcCouplingVec_two (lVM lMs : ℝ) : vmcCouplingVec lVM lMs 2 = lVM := by rfl

/-- Axial boundary forcing vector $\mathbf{f}_0 = (f_0, 0, \dots, 0)^T \in \mathbb{R}^N$ applied
exclusively to the first (volumetric) channel (`\label{eq:boundary_forcing}`). -/
def axialForcing (N : ℕ) (f₀ : ℝ) : Fin N → ℝ :=
  fun i ↦ if (i : ℕ) = 0 then f₀ else 0

theorem axialForcing_def (N : ℕ) (f₀ : ℝ) :
    axialForcing N f₀ = fun i : Fin N ↦ if (i : ℕ) = 0 then f₀ else 0 := by rfl

@[simp]
theorem axialForcing_apply (N : ℕ) (f₀ : ℝ) (i : Fin N) :
    axialForcing N f₀ i = if (i : ℕ) = 0 then f₀ else 0 := by rfl

/-- Rate of boundary work injected into the VMC null mode under axial traction $f_0$
(`\label{eq:boundary_coupling_proof}`):
$\mathcal{W}_{\mathrm{inject}} = L_{Ms} f_0 / \sqrt{L_{VM}^2 + L_{Ms}^2}$. -/
noncomputable def boundaryWorkRate (lVM lMs f₀ : ℝ) : ℝ :=
  lMs * f₀ / Real.sqrt (lVM ^ 2 + lMs ^ 2)

theorem boundaryWorkRate_def (lVM lMs f₀ : ℝ) :
    boundaryWorkRate lVM lMs f₀ = lMs * f₀ / Real.sqrt (lVM ^ 2 + lMs ^ 2) := by rfl

/-- Four-channel ($N = 4$) tridiagonal skew-symmetric Stable Layer operator $\mathsf{L}_4$
with couplings $L_{VM}, L_{MC}, L_{CE}$. -/
def fourChannelMatrix (lVM lMC lCE : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, lVM, 0, 0], ![-lVM, 0, lMC, 0], ![0, -lMC, 0, lCE], ![0, 0, -lCE, 0]]

theorem fourChannelMatrix_def (lVM lMC lCE : ℝ) :
    fourChannelMatrix lVM lMC lCE =
      Matrix.of ![![0, lVM, 0, 0], ![-lVM, 0, lMC, 0],
        ![0, -lMC, 0, lCE], ![0, 0, -lCE, 0]] := by rfl

@[simp]
theorem transpose_fourChannelMatrix (lVM lMC lCE : ℝ) :
    (fourChannelMatrix lVM lMC lCE)ᵀ = -fourChannelMatrix lVM lMC lCE := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourChannelMatrix]

/-- Shifted equilibrium orbit center $\mathbf{q}_{\mathrm{center}} = -\mathsf{L}_4^{-1}\mathbf{f}_0$
for the four-channel Stable Layer under axial forcing $f_0$. -/
noncomputable def fourChannelCenter (lVM lMC lCE f₀ : ℝ) : Fin 4 → ℝ :=
  ![0, -f₀ / lVM, 0, -(lMC * f₀) / (lVM * lCE)]

theorem fourChannelCenter_def (lVM lMC lCE f₀ : ℝ) :
    fourChannelCenter lVM lMC lCE f₀ = ![0, -f₀ / lVM, 0, -(lMC * f₀) / (lVM * lCE)] := by rfl

/-! ### 4. Gateway Numbers and 2-D Reduced Transient Amplification -/

section GatewayNumbers

open scoped Matrix.Norms.L2Operator

/-- Basis-invariant Gateway number (`\label{def:Ginv}`, `\label{eq:G_inv_def}`):
$\mathcal{G}_{\mathrm{inv}}(\mathsf{D}, \mathsf{L}) =
\|\mathsf{D}^{-1/2} \mathsf{L} \mathsf{D}^{-1/2}\|_2^2$
for a strictly positive definite dissipative matrix $\mathsf{D}$ and channel matrix $\mathsf{L}$. -/
noncomputable def gatewayNumberInv {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℝ} (hD : D.PosDef) (L : Matrix n n ℝ) : ℝ :=
  ‖hD.invSqrt * L * hD.invSqrt‖ ^ 2

theorem gatewayNumberInv_def {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℝ} (hD : D.PosDef) (L : Matrix n n ℝ) :
    gatewayNumberInv hD L = ‖hD.invSqrt * L * hD.invSqrt‖ ^ 2 := by rfl

/-- Minimum eigenvalue $\lambda_{\min}(\mathsf{D})$ of a real symmetric matrix $\mathsf{D}$ on a
nonempty finite index set. -/
noncomputable def minEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues

theorem minEig_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) :
    minEig hD = Finset.univ.inf' Finset.univ_nonempty hD.eigenvalues := by rfl

/-- Maximum eigenvalue $\lambda_{\max}(\mathsf{D})$ of a real symmetric matrix $\mathsf{D}$ on a
nonempty finite index set. -/
noncomputable def maxEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hD.eigenvalues

theorem maxEig_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) :
    maxEig hD = Finset.univ.sup' Finset.univ_nonempty hD.eigenvalues := by rfl

/-- Non-basis-invariant Gateway spectral ratio (`\label{eq:gateway_number}`):
$\mathcal{G}(\mathsf{D}, \mathsf{L}) =
\|\mathsf{L}\|_2^2 / (\sigma_{\min}(\mathsf{D}) \sigma_{\max}(\mathsf{D}))$. -/
noncomputable def gatewayNumberBound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) (L : Matrix n n ℝ) : ℝ :=
  ‖L‖ ^ 2 / (minEig hD * maxEig hD)

theorem gatewayNumberBound_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {D : Matrix n n ℝ} (hD : D.IsHermitian) (L : Matrix n n ℝ) :
    gatewayNumberBound hD L = ‖L‖ ^ 2 / (minEig hD * maxEig hD) := by rfl

end GatewayNumbers

/-- Effective $2 \times 2$ reduced constitutive operator
$\mathsf{A}_{\mathrm{eff}} = \begin{pmatrix} d_{\min} & \omega \\ -\omega & d_{\max} \end{pmatrix}$
governing two-mode damped oscillatory coupling (`\label{eq:2D_reduced}`). -/
def effOp2D (dMin dMax ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![dMin, ω], ![-ω, dMax]]

theorem effOp2D_def (dMin dMax ω : ℝ) :
    effOp2D dMin dMax ω = Matrix.of ![![dMin, ω], ![-ω, dMax]] := by rfl

/-- Exchange (first Pauli spin) matrix
$J = \sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
in the non-normality commutator $[\mathsf{A}_{\mathrm{eff}}, \mathsf{A}_{\mathrm{eff}}^T]$. -/
def pauliX2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

theorem pauliX2_def : pauliX2 = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Reduced oscillation frequency $\Omega = \sqrt{\omega^2 - (d_{\max} - d_{\min})^2 / 4}$ of the
$2 \times 2$ underdamped system (`\label{eq:M_general}`). -/
noncomputable def reducedFreq (dMin dMax ω : ℝ) : ℝ :=
  Real.sqrt (ω ^ 2 - (dMax - dMin) ^ 2 / 4)

theorem reducedFreq_def (dMin dMax ω : ℝ) :
    reducedFreq dMin dMax ω = Real.sqrt (ω ^ 2 - (dMax - dMin) ^ 2 / 4) := by rfl

/-- General anisotropic transient excursion peak magnitude (`\label{eq:M_general}`), given by
$\frac{\omega}{\sqrt{d_{\min} d_{\max} + \omega^2}}
\exp\left(-\frac{(d_{\min} + d_{\max})\varphi}{2\Omega}\right)$
with $\varphi = \arctan(2\Omega / (d_{\min} + d_{\max}))$. -/
noncomputable def transientPeakGeneral (dMin dMax ω : ℝ) : ℝ :=
  let Ω := reducedFreq dMin dMax ω
  let φ := Real.arctan (2 * Ω / (dMin + dMax))
  (ω / Real.sqrt (dMin * dMax + ω ^ 2)) * Real.exp (-((dMin + dMax) * φ / (2 * Ω)))

theorem transientPeakGeneral_def (dMin dMax ω : ℝ) :
    transientPeakGeneral dMin dMax ω =
      (ω / Real.sqrt (dMin * dMax + ω ^ 2)) *
        Real.exp (-((dMin + dMax) *
          Real.arctan (2 * reducedFreq dMin dMax ω / (dMin + dMax)) /
          (2 * reducedFreq dMin dMax ω))) := by rfl

/-- Isotropic transient excursion peak function $M(\mathcal{G}_{\mathrm{inv}})$ on $[0, \infty)$
(`\label{eq:M_isotropic}`), equal to $0$ at $\mathcal{G}_{\mathrm{inv}} \le 0$ and
$\sqrt{\frac{G}{1 + G}} \exp(-\arctan(\sqrt{G}) / \sqrt{G})$ for $G > 0$. -/
noncomputable def transientPeakIso (G : ℝ) : ℝ :=
  if G ≤ 0 then 0
  else Real.sqrt (G / (1 + G)) * Real.exp (-(Real.arctan (Real.sqrt G) / Real.sqrt G))

theorem transientPeakIso_def (G : ℝ) :
    transientPeakIso G =
      if G ≤ 0 then 0
      else Real.sqrt (G / (1 + G)) *
        Real.exp (-(Real.arctan (Real.sqrt G) / Real.sqrt G)) := by rfl

@[simp]
theorem transientPeakIso_zero : transientPeakIso 0 = 0 := by
  simp [transientPeakIso]

theorem transientPeakIso_of_pos {G : ℝ} (hG : 0 < G) :
    transientPeakIso G =
      Real.sqrt (G / (1 + G)) *
        Real.exp (-(Real.arctan (Real.sqrt G) / Real.sqrt G)) := by
  simp [transientPeakIso, not_le.mpr hG]

end Papers.arxiv_2607_18995
