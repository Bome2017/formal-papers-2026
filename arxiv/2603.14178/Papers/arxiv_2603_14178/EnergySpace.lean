module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Bilinear
public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Lipschitz
public import «Papers».arxiv_2603_14178.HybridMeasure

/-!
# Hybrid Energy Space $\mathcal{H}_\alpha(\mathbb{T})$, Energy Decomposition, and Interface Estimate

This module formalizes the hybrid energy space $\mathcal{H}_\alpha(\mathbb{T})$, the off-diagonal
fractional kernel $K_\alpha(x, y)$ (Section 2.1, lines 130–137), the quadratic nonlocal energy
$\mathcal{E}_\alpha(u)$ (`\eqref{eq:def-energy}`) and its symmetric bilinear form
$\mathfrak{a}(u, \varphi)$ (`\eqref{eq:def-bilinear}`) defined directly as product integrals over
$(\mathbb{T} \times \mathbb{T}, \mu \otimes \mu)$, the three-phase decomposition
$\mathcal{E}_\alpha = \mathcal{E}_{\mathrm{cc}} + 2\mathcal{E}_{\mathrm{cd}} +
\mathcal{E}_{\mathrm{dd}}$ (Proposition 2.3), and the continuous-discrete interface estimate
(Lemma 2.4) from Sections 2.1–2.2 and 3.1 of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and
Khidir Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale:
coercivity and weak solvability* (`arXiv:2603.14178v2`).

## Main declarations

- **Hybrid energy space carrier and embedding into $L^2(\mathbb{T}, \mu)$**:
  - `Papers.«arxiv-2603.14178».HybridSpace`, `Papers.«arxiv-2603.14178».HybridSpace.coeff`,
    `Papers.«arxiv-2603.14178».HybridSpace.toHybridL2`,
    `Papers.«arxiv-2603.14178».HybridSpace.instAddCommGroup`,
    `Papers.«arxiv-2603.14178».HybridSpace.instModuleReal`.
- **Off-diagonal fractional kernel, energy decomposition, and bilinear form**:
  - `Papers.«arxiv-2603.14178».hybridKernel`, `Papers.«arxiv-2603.14178».hybridKernel_self`,
    `Papers.«arxiv-2603.14178».hybridKernel_of_ne`,
    `Papers.«arxiv-2603.14178».hybridKernel_of_ne_div`,
    `Papers.«arxiv-2603.14178».hybridKernel_symm`,
    `Papers.«arxiv-2603.14178».hybridKernel_nonneg`,
    `Papers.«arxiv-2603.14178».measurable_hybridKernel`.
  - `Papers.«arxiv-2603.14178».energyCC`, `Papers.«arxiv-2603.14178».energyCD`,
    `Papers.«arxiv-2603.14178».energyDD`, `Papers.«arxiv-2603.14178».hybridEnergy`,
    `Papers.«arxiv-2603.14178».bilinCC`, `Papers.«arxiv-2603.14178».bilinCD`,
    `Papers.«arxiv-2603.14178».bilinDD`, `Papers.«arxiv-2603.14178».hybridBilin`.
  - `Papers.«arxiv-2603.14178».integrable_interface_fiber`,
    `Papers.«arxiv-2603.14178».integrable_hybridBilin_kernel`,
    `Papers.«arxiv-2603.14178».hybridBilin_self`,
    `Papers.«arxiv-2603.14178».hybridBilin_decomposition`,
    `Papers.«arxiv-2603.14178».hybridEnergy_decomposition`,
    `Papers.«arxiv-2603.14178».hybridEnergy_decomposition_nodes`.
- **Interface estimate**:
  - `Papers.«arxiv-2603.14178».interface_estimate`,
    `Papers.«arxiv-2603.14178».interface_estimate_nodes`.

## Source correspondence

Formalizes Sections 2.1–2.2 and 3.1 of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and
Khidir Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale:
coercivity and weak solvability* (`arXiv:2603.14178v2`):

- Section 2.1 (`\label{eq:def-energy}`, `\label{eq:def-Hnorm}`, lines 130–159): `hybridKernel`,
  `HybridSpace`, `hybridEnergy`, `hybridEnergy_def`.
- Proposition 2.3 (`\label{prop:decomposition}`,
  `\eqref{eq:energy-decomposition}`–`\eqref{eq:Edd}`, lines 220–234): `energyCC`, `energyCD`,
  `energyDD`, `hybridBilin_decomposition`, `hybridEnergy_decomposition`,
  `hybridEnergy_decomposition_nodes`.
- Lemma 2.4 (`\label{lem:interface-estimate}`, `\eqref{eq:interface-equivalence}`,
  lines 248–255): `interface_estimate`, `interface_estimate_nodes`.
- Section 3.1 (`\eqref{eq:def-bilinear}`, lines 413–418): `hybridBilin`, `hybridBilin_def`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Carrier $\mathcal{H}_\alpha(\mathbb{T})$ and algebraic structure -/

/-- The hybrid energy space $\mathcal{H}_\alpha(\mathbb{T}) = \{u = (v, a_2, \dots, a_{N+1}) :
v \in H^\alpha(0, 1),\ a_k \in \mathbb{R}\}$ pairing a continuous profile
`cont : GagliardoH α (Set.Ioo 0 1)` with a discrete nodal vector `disc : EuclideanSpace ℝ (Fin N)`.
-/
@[ext]
structure HybridSpace (N : ℕ) (α : ℝ) where
  /-- Continuous component $v \in H^\alpha(0, 1)$. -/
  cont : GagliardoH α (Set.Ioo (0 : ℝ) 1)
  /-- Discrete nodal vector $(a_2, \dots, a_{N+1}) \in \mathbb{R}^N$. -/
  disc : EuclideanSpace ℝ (Fin N)

namespace HybridSpace

/-- Discrete nodal value $a_k$ indexed by $k \in \{2, \dots, N + 1\}$ (defaulting to $0$ outside
`hybridDiscreteNodes N`). -/
def coeff {N : ℕ} {α : ℝ} (u : HybridSpace N α) (k : ℕ) : ℝ :=
  if hk : k ∈ hybridDiscreteNodes N then u.disc ((hybridNodeEquiv N).symm ⟨k, hk⟩) else 0

theorem coeff_def {N : ℕ} {α : ℝ} (u : HybridSpace N α) (k : ℕ) :
    u.coeff k =
      if hk : k ∈ hybridDiscreteNodes N then u.disc ((hybridNodeEquiv N).symm ⟨k, hk⟩) else 0 := by
  unfold coeff; rfl

theorem coeff_hybridNodeNat {N : ℕ} {α : ℝ} (u : HybridSpace N α) (i : Fin N) :
    u.coeff (hybridNodeNat i) = u.disc i := by
  rw [coeff_def]
  split_ifs with hmem
  · have hsub : (⟨hybridNodeNat i, hmem⟩ : hybridDiscreteNodes N) = hybridNodeEquiv N i :=
      Subtype.ext ((hybridNodeNat_def i).trans (coe_hybridNodeEquiv_apply i).symm)
    rw [hsub]
    exact congrArg u.disc.ofLp ((hybridNodeEquiv N).symm_apply_apply i)
  · exact False.elim (hmem (hybridNodeNat_mem_hybridDiscreteNodes i))

/-- Sum of squared discrete coefficients over $\{2, \dots, N + 1\}$ equals the `Fin N` sum. -/
theorem sum_hybridDiscreteNodes_coeff_sq {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    ∑ k ∈ hybridDiscreteNodes N, |u.coeff k| ^ 2 = ∑ i : Fin N, |u.disc i| ^ 2 := by
  rw [sum_hybridDiscreteNodes_eq_sum_fin]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_hybridNodeNat]

/-- Canonical embedding of $u = (v, a_2, \dots, a_{N+1}) \in \mathcal{H}_\alpha(\mathbb{T})$ into
$L^2(\mathbb{T}, \mu)$. -/
def toHybridL2 {N : ℕ} {α : ℝ} (u : HybridSpace N α) : Lp ℝ 2 (hybridMeasure N) :=
  (hybridL2Equiv N).symm (WithLp.toLp 2 (u.cont.toLp, u.disc))

theorem toHybridL2_def {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u.toHybridL2 = (hybridL2Equiv N).symm (WithLp.toLp 2 (u.cont.toLp, u.disc)) := by
  unfold toHybridL2; rfl

theorem toHybridL2_coeFn {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    (u.toHybridL2 : ℝ → ℝ) =ᵐ[hybridMeasure N]
      hybridCombine N (u.cont.toLp : ℝ → ℝ) u.disc.ofLp := by
  rw [toHybridL2_def]
  exact hybridL2Equiv_symm_coeFn N _

theorem toHybridL2_ae_eq_restrict_Ioo {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    (u.toHybridL2 : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      (u.cont.toLp : ℝ → ℝ) :=
  (ae_eq_hybridMeasure_iff.mp u.toHybridL2_coeFn).1.trans
    (hybridCombine_ae_eq_restrict_Ioo N _ _)

theorem toHybridL2_hybridNode {N : ℕ} {α : ℝ} (u : HybridSpace N α) (i : Fin N) :
    (u.toHybridL2 : ℝ → ℝ) (hybridNode i) = u.disc i := by
  have h := (ae_eq_hybridMeasure_iff.mp u.toHybridL2_coeFn).2 i
  exact h.trans (hybridCombine_hybridNode N _ _ i)

@[simp, grind =]
theorem toHybridL2_natCast_of_mem {N k : ℕ} {α : ℝ} (u : HybridSpace N α)
    (hk : k ∈ hybridDiscreteNodes N) :
    (u.toHybridL2 : ℝ → ℝ) (k : ℝ) = u.coeff k := by
  have h := (ae_eq_hybridMeasure_iff_nodes.mp u.toHybridL2_coeFn).2 k hk
  rw [h, hybridCombine_of_mem_hybridDiscreteNodes _ _ hk, coeff_def]
  split_ifs
  exact congrArg u.disc.ofLp (Fin.ext (val_hybridNodeEquiv_symm_apply ⟨k, hk⟩).symm)

instance instZero {N : ℕ} {α : ℝ} : Zero (HybridSpace N α) := ⟨⟨0, 0⟩⟩
instance instInhabited {N : ℕ} {α : ℝ} : Inhabited (HybridSpace N α) := ⟨0⟩
instance instAdd {N : ℕ} {α : ℝ} : Add (HybridSpace N α) :=
  ⟨fun u w ↦ ⟨u.cont + w.cont, u.disc + w.disc⟩⟩
instance instNeg {N : ℕ} {α : ℝ} : Neg (HybridSpace N α) := ⟨fun u ↦ ⟨-u.cont, -u.disc⟩⟩
instance instSub {N : ℕ} {α : ℝ} : Sub (HybridSpace N α) :=
  ⟨fun u w ↦ ⟨u.cont - w.cont, u.disc - w.disc⟩⟩
instance instSMulNat {N : ℕ} {α : ℝ} : SMul ℕ (HybridSpace N α) :=
  ⟨fun n u ↦ ⟨n • u.cont, n • u.disc⟩⟩
instance instSMulInt {N : ℕ} {α : ℝ} : SMul ℤ (HybridSpace N α) :=
  ⟨fun z u ↦ ⟨z • u.cont, z • u.disc⟩⟩
instance instSMulReal {N : ℕ} {α : ℝ} : SMul ℝ (HybridSpace N α) :=
  ⟨fun c u ↦ ⟨c • u.cont, c • u.disc⟩⟩

@[simp, grind =] theorem zero_cont {N : ℕ} {α : ℝ} : (0 : HybridSpace N α).cont = 0 := rfl
@[simp, grind =] theorem zero_disc {N : ℕ} {α : ℝ} : (0 : HybridSpace N α).disc = 0 := rfl
@[simp, grind =] theorem add_cont {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    (u + w).cont = u.cont + w.cont := rfl
@[simp, grind =] theorem add_disc {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    (u + w).disc = u.disc + w.disc := rfl
@[simp, grind =] theorem neg_cont {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    (-u).cont = -u.cont := rfl
@[simp, grind =] theorem neg_disc {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    (-u).disc = -u.disc := rfl
@[simp, grind =] theorem sub_cont {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    (u - w).cont = u.cont - w.cont := rfl
@[simp, grind =] theorem sub_disc {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    (u - w).disc = u.disc - w.disc := rfl
@[simp, grind =] theorem smul_cont {N : ℕ} {α : ℝ} (c : ℝ) (u : HybridSpace N α) :
    (c • u).cont = c • u.cont := rfl
@[simp, grind =] theorem smul_disc {N : ℕ} {α : ℝ} (c : ℝ) (u : HybridSpace N α) :
    (c • u).disc = c • u.disc := rfl

instance instAddCommGroup {N : ℕ} {α : ℝ} : AddCommGroup (HybridSpace N α) :=
  Function.Injective.addCommGroup (fun u : HybridSpace N α ↦ (u.cont, u.disc))
    (fun _ _ h ↦ HybridSpace.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal {N : ℕ} {α : ℝ} : Module ℝ (HybridSpace N α) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : HybridSpace N α ↦ (u.cont, u.disc), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ HybridSpace.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    (fun _ _ ↦ rfl)

@[simp, grind =]
theorem toHybridL2_zero {N : ℕ} {α : ℝ} : (0 : HybridSpace N α).toHybridL2 = 0 := by
  rw [toHybridL2_def, zero_cont, GagliardoH.toLp_zero, zero_disc]
  exact map_zero _

@[simp, grind =]
theorem toHybridL2_add {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    (u + w).toHybridL2 = u.toHybridL2 + w.toHybridL2 := by
  rw [toHybridL2_def, toHybridL2_def, toHybridL2_def, ← map_add]
  congr 1

@[simp, grind =]
theorem toHybridL2_neg {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    (-u).toHybridL2 = -u.toHybridL2 := by
  rw [toHybridL2_def, toHybridL2_def, ← map_neg]
  congr 1

@[simp, grind =]
theorem toHybridL2_sub {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    (u - w).toHybridL2 = u.toHybridL2 - w.toHybridL2 := by
  rw [sub_eq_add_neg, toHybridL2_add, toHybridL2_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem toHybridL2_smul {N : ℕ} {α : ℝ} (c : ℝ) (u : HybridSpace N α) :
    (c • u).toHybridL2 = c • u.toHybridL2 := by
  rw [toHybridL2_def, toHybridL2_def, ← map_smul]
  congr 1

/-- Squared $L^2(\mathbb{T}, \mu)$ norm of `u.toHybridL2`. -/
theorem norm_sq_toHybridL2 {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    ‖u.toHybridL2‖ ^ 2 = ‖u.cont.toLp‖ ^ 2 + ∑ i : Fin N, |u.disc i| ^ 2 := by
  rw [norm_sq_hybridL2, toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- $L^2(\mathbb{T}, \mu)$ inner product of `u.toHybridL2` and `w.toHybridL2`. -/
theorem inner_toHybridL2 {N : ℕ} {α : ℝ} (u w : HybridSpace N α) :
    ⟪u.toHybridL2, w.toHybridL2⟫_ℝ =
      ⟪u.cont.toLp, w.cont.toLp⟫_ℝ + ∑ i : Fin N, u.disc i * w.disc i := by
  rw [inner_hybridL2, toHybridL2_def, toHybridL2_def,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

end HybridSpace

/-! ### 2. Energy components, bilinear form $\mathfrak{a}$, and Proposition 2.3 -/

/-- Continuous-continuous Gagliardo energy $\mathcal{E}_{\mathrm{cc}}(v) = [v]_{H^\alpha(0, 1)}^2$.
-/
def energyCC (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) : ℝ :=
  gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v

theorem energyCC_def (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) :
    energyCC α v = gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v := by
  unfold energyCC; rfl

/-- Continuous-continuous Gagliardo bilinear form on $H^\alpha(0, 1)$. -/
def bilinCC (α : ℝ) (v ψ : GagliardoH α (Set.Ioo (0 : ℝ) 1)) : ℝ :=
  gagliardoBilin α (Set.Ioo (0 : ℝ) 1) v ψ

theorem bilinCC_def (α : ℝ) (v ψ : GagliardoH α (Set.Ioo (0 : ℝ) 1)) :
    bilinCC α v ψ = gagliardoBilin α (Set.Ioo (0 : ℝ) 1) v ψ := by
  unfold bilinCC; rfl

/-- Continuous-discrete interface energy
$\mathcal{E}_{\mathrm{cd}}(v, a) =
\sum_{k=2}^{N+1} \int_0^1 \frac{|a_k - v(x)|^2}{|k - x|^{1+2\alpha}}\,dx$. -/
def energyCD {N : ℕ} (α : ℝ) (u : HybridSpace N α) : ℝ :=
  ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1,
    |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α)

theorem energyCD_def {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    energyCD α u = ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1,
      |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α) := by
  unfold energyCD; rfl

/-- Node-set spelling of `energyCD`. -/
theorem energyCD_eq_sum_nodes {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    energyCD α u = ∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1,
      |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(k : ℝ) - x| ^ (1 + 2 * α) := by
  rw [energyCD_def, sum_hybridDiscreteNodes_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [u.coeff_hybridNodeNat i, natCast_hybridNodeNat, ← hybridNode_def]

/-- Continuous-discrete interface bilinear form
$\sum_{k=2}^{N+1} \int_0^1 \frac{(a_k - v(x))(b_k - \psi(x))}{|k - x|^{1+2\alpha}}\,dx$. -/
def bilinCD {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) : ℝ :=
  ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1,
    (u.disc i - (u.cont.toLp : ℝ → ℝ) x) * (φ.disc i - (φ.cont.toLp : ℝ → ℝ) x) /
      |hybridNode i - x| ^ (1 + 2 * α)

theorem bilinCD_def {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    bilinCD α u φ = ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1,
      (u.disc i - (u.cont.toLp : ℝ → ℝ) x) * (φ.disc i - (φ.cont.toLp : ℝ → ℝ) x) /
        |hybridNode i - x| ^ (1 + 2 * α) := by
  unfold bilinCD; rfl

/-- Node-set spelling of `bilinCD`. -/
theorem bilinCD_eq_sum_nodes {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    bilinCD α u φ = ∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1,
      (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
        |(k : ℝ) - x| ^ (1 + 2 * α) := by
  rw [bilinCD_def, sum_hybridDiscreteNodes_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [u.coeff_hybridNodeNat i, φ.coeff_hybridNodeNat i, natCast_hybridNodeNat, ← hybridNode_def]

/-- Discrete-discrete energy
$\mathcal{E}_{\mathrm{dd}}(a) = \sum_{i \ne j} \frac{|a_i - a_j|^2}{|i - j|^{1+2\alpha}}$. -/
def energyDD {N : ℕ} (α : ℝ) (a : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
    |a p.1 - a p.2| ^ 2 / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)

theorem energyDD_def {N : ℕ} (α : ℝ) (a : EuclideanSpace ℝ (Fin N)) :
    energyDD α a =
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        |a p.1 - a p.2| ^ 2 / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) := by
  unfold energyDD; rfl

/-- Node-set spelling of `energyDD`. -/
theorem energyDD_eq_sum_nodes {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    energyDD α u.disc =
      ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        |u.coeff p.1 - u.coeff p.2| ^ 2 / |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α) := by
  rw [energyDD_def,
    sum_offDiag_hybridDiscreteNodes_eq_sum_fin N
      (fun k m ↦ |u.coeff k - u.coeff m| ^ 2 / |(k : ℝ) - (m : ℝ)| ^ (1 + 2 * α))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [u.coeff_hybridNodeNat p.1, u.coeff_hybridNodeNat p.2,
    natCast_hybridNodeNat, natCast_hybridNodeNat, ← hybridNode_def, ← hybridNode_def]

/-- Discrete-discrete bilinear form
$\sum_{i \ne j} \frac{(a_i - a_j)(b_i - b_j)}{|i - j|^{1+2\alpha}}$. -/
def bilinDD {N : ℕ} (α : ℝ) (a b : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
    (a p.1 - a p.2) * (b p.1 - b p.2) / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)

theorem bilinDD_def {N : ℕ} (α : ℝ) (a b : EuclideanSpace ℝ (Fin N)) :
    bilinDD α a b =
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        (a p.1 - a p.2) * (b p.1 - b p.2) / |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) := by
  unfold bilinDD; rfl

/-- Node-set spelling of `bilinDD`. -/
theorem bilinDD_eq_sum_nodes {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    bilinDD α u.disc φ.disc =
      ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        (u.coeff p.1 - u.coeff p.2) * (φ.coeff p.1 - φ.coeff p.2) /
          |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α) := by
  rw [bilinDD_def,
    sum_offDiag_hybridDiscreteNodes_eq_sum_fin N
      (fun k m ↦ (u.coeff k - u.coeff m) * (φ.coeff k - φ.coeff m) /
        |(k : ℝ) - (m : ℝ)| ^ (1 + 2 * α))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [u.coeff_hybridNodeNat p.1, u.coeff_hybridNodeNat p.2,
    φ.coeff_hybridNodeNat p.1, φ.coeff_hybridNodeNat p.2,
    natCast_hybridNodeNat, natCast_hybridNodeNat, ← hybridNode_def, ← hybridNode_def]

/-- Off-diagonal fractional kernel $K_\alpha(x, y) = |x - y|^{-1-2\alpha}$ for $x \ne y$
and $K_\alpha(x, x) = 0$ (Section 2.1, lines 132–136). -/
def hybridKernel (α x y : ℝ) : ℝ :=
  if x = y then 0 else |x - y| ^ (-(1 + 2 * α))

theorem hybridKernel_def (α x y : ℝ) :
    hybridKernel α x y = if x = y then 0 else |x - y| ^ (-(1 + 2 * α)) := by
  unfold hybridKernel; rfl

@[simp]
theorem hybridKernel_self (α x : ℝ) : hybridKernel α x x = 0 := by
  rw [hybridKernel_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem hybridKernel_of_ne (α : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    hybridKernel α x y = |x - y| ^ (-(1 + 2 * α)) := by
  rw [hybridKernel_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hxy

theorem hybridKernel_of_ne_div (α : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    hybridKernel α x y = 1 / |x - y| ^ (1 + 2 * α) := by
  rw [hybridKernel_of_ne α hxy, Real.rpow_neg (abs_nonneg _), one_div]

theorem hybridKernel_symm (α x y : ℝ) : hybridKernel α x y = hybridKernel α y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [hybridKernel_of_ne α h, hybridKernel_of_ne α (Ne.symm h), abs_sub_comm]

theorem hybridKernel_nonneg (α x y : ℝ) : 0 ≤ hybridKernel α x y := by
  rw [hybridKernel_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (abs_nonneg _) _

theorem measurable_hybridKernel (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ hybridKernel α p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ hybridKernel α p.1 p.2) =
      fun p ↦ if p.1 = p.2 then 0 else |p.1 - p.2| ^ (-(1 + 2 * α)) := by
    ext p; exact hybridKernel_def α p.1 p.2
  rw [hfun]
  exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet measurable_const
    (((continuous_fst.sub continuous_snd).abs).measurable.pow_const _)

/-- Total quadratic nonlocal hybrid energy (`\eqref{eq:def-energy}`):
$\mathcal{E}_\alpha(u) = \iint_{\mathbb{T}\times\mathbb{T}}
K_\alpha(x,y)|u(x)-u(y)|^2\,d\mu(x)\,d\mu(y)$. -/
def hybridEnergy {N : ℕ} (α : ℝ) (u : HybridSpace N α) : ℝ :=
  ∫ p, hybridKernel α p.1 p.2 *
      |(u.toHybridL2 : ℝ → ℝ) p.1 - (u.toHybridL2 : ℝ → ℝ) p.2| ^ 2
    ∂((hybridMeasure N).prod (hybridMeasure N))

theorem hybridEnergy_def {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    hybridEnergy α u =
      ∫ p, hybridKernel α p.1 p.2 *
          |(u.toHybridL2 : ℝ → ℝ) p.1 - (u.toHybridL2 : ℝ → ℝ) p.2| ^ 2
        ∂((hybridMeasure N).prod (hybridMeasure N)) := by
  unfold hybridEnergy; rfl

/-- Total symmetric nonlocal bilinear form (`\eqref{eq:def-bilinear}`):
$\mathfrak{a}(u, \varphi) = \iint_{\mathbb{T}\times\mathbb{T}}
K_\alpha(x,y)(u(x)-u(y))(\varphi(x)-\varphi(y))\,d\mu(x)\,d\mu(y)$. -/
def hybridBilin {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) : ℝ :=
  ∫ p, hybridKernel α p.1 p.2 *
      (((u.toHybridL2 : ℝ → ℝ) p.1 - (u.toHybridL2 : ℝ → ℝ) p.2) *
        ((φ.toHybridL2 : ℝ → ℝ) p.1 - (φ.toHybridL2 : ℝ → ℝ) p.2))
    ∂((hybridMeasure N).prod (hybridMeasure N))

theorem hybridBilin_def {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    hybridBilin α u φ =
      ∫ p, hybridKernel α p.1 p.2 *
          (((u.toHybridL2 : ℝ → ℝ) p.1 - (u.toHybridL2 : ℝ → ℝ) p.2) *
            ((φ.toHybridL2 : ℝ → ℝ) p.1 - (φ.toHybridL2 : ℝ → ℝ) p.2))
        ∂((hybridMeasure N).prod (hybridMeasure N)) := by
  unfold hybridBilin; rfl

theorem hybridBilin_self {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    hybridBilin α u u = hybridEnergy α u := by
  rw [hybridBilin_def, hybridEnergy_def]
  congr 1 with p
  rw [sq_abs, sq]

/-- Integrability of each continuous-discrete interface fiber on `(0, 1)` for every `α : ℝ`. -/
theorem integrable_interface_fiber {N k : ℕ} {α : ℝ}
    (hk : k ∈ hybridDiscreteNodes N) (u φ : HybridSpace N α) :
    IntegrableOn
      (fun x : ℝ ↦
        (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) /
          |(k : ℝ) - x| ^ (1 + 2 * α))
      (Set.Ioo (0 : ℝ) 1) volume := by
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hu_lp : MemLp (fun x : ℝ ↦ u.coeff k - (u.cont.toLp : ℝ → ℝ) x) 2 μ₀ :=
    (memLp_const _).sub (Lp.memLp u.cont.toLp)
  have hφ_lp : MemLp (fun x : ℝ ↦ φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) 2 μ₀ :=
    (memLp_const _).sub (Lp.memLp φ.cont.toLp)
  have hnum_int : Integrable
      (fun x : ℝ ↦ (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x))
      μ₀ :=
    hu_lp.integrable_mul hφ_lp
  have hwt_contOn : ContinuousOn
      (fun x : ℝ ↦ (|(k : ℝ) - x| ^ (1 + 2 * α))⁻¹) (Set.Ioo (0 : ℝ) 1) := by
    have hbase : ContinuousOn (fun x : ℝ ↦ |(k : ℝ) - x| ^ (1 + 2 * α)) (Set.Ioo (0 : ℝ) 1) :=
      ((continuous_const.sub continuous_id).abs.continuousOn).rpow_const fun x hx ↦
        Or.inl (zero_lt_one.trans_le
          (one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes hk
            (Set.Ioo_subset_Icc_self hx))).ne'
    refine hbase.inv₀ fun x hx ↦ ?_
    have h1 : 1 ≤ |(k : ℝ) - x| :=
      one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes hk (Set.Ioo_subset_Icc_self hx)
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _).ne'
  have hwt_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (|(k : ℝ) - x| ^ (1 + 2 * α))⁻¹) μ₀ :=
    hwt_contOn.aestronglyMeasurable measurableSet_Ioo
  let M : ℝ := max 1 (((N : ℝ) + 1) ^ (-(1 + 2 * α)))
  have hwt_bdd : ∀ᵐ x ∂μ₀, ‖(|(k : ℝ) - x| ^ (1 + 2 * α))⁻¹‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have h1 : 1 ≤ |(k : ℝ) - x| :=
      one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes hk hxIcc
    have hle : |(k : ℝ) - x| ≤ (N : ℝ) + 1 :=
      abs_natCast_sub_le_of_mem_hybridDiscreteNodes hk hxIcc
    have hpos : 0 < |(k : ℝ) - x| := zero_lt_one.trans_le h1
    have hrpow_pos : 0 < |(k : ℝ) - x| ^ (1 + 2 * α) := Real.rpow_pos_of_pos hpos _
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpow_pos)]
    rcases le_total (0 : ℝ) (1 + 2 * α) with hnonneg | hnonpos
    · exact (inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hnonneg)).trans (le_max_left _ _)
    · have hrpow : ((N : ℝ) + 1) ^ (1 + 2 * α) ≤ |(k : ℝ) - x| ^ (1 + 2 * α) :=
        Real.rpow_le_rpow_of_nonpos hpos hle hnonpos
      have hinv : (|(k : ℝ) - x| ^ (1 + 2 * α))⁻¹ ≤ (((N : ℝ) + 1) ^ (1 + 2 * α))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hrpow
      exact (hinv.trans_eq (Real.rpow_neg (by positivity) _).symm).trans (le_max_right _ _)
  refine (hnum_int.bdd_mul hwt_meas hwt_bdd).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mul_comm, ← div_eq_mul_inv]

/-- Product-measure integrability of the nonlocal bilinear kernel on
$(\mathbb{T} \times \mathbb{T}, \mu \otimes \mu)$ for every `α : ℝ`. -/
theorem integrable_hybridBilin_kernel {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    Integrable
      (fun p : ℝ × ℝ ↦
        hybridKernel α p.1 p.2 *
          (((u.toHybridL2 : ℝ → ℝ) p.1 - (u.toHybridL2 : ℝ → ℝ) p.2) *
            ((φ.toHybridL2 : ℝ → ℝ) p.1 - (φ.toHybridL2 : ℝ → ℝ) p.2)))
      ((hybridMeasure N).prod (hybridMeasure N)) := by
  let U : ℝ → ℝ := (u.toHybridL2 : ℝ → ℝ)
  let Φ : ℝ → ℝ := (φ.toHybridL2 : ℝ → ℝ)
  let K : ℝ × ℝ → ℝ :=
    fun p ↦ hybridKernel α p.1 p.2 * ((U p.1 - U p.2) * (Φ p.1 - Φ p.2))
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hcc_int : Integrable K (μ₀.prod μ₀) := by
    refine (integrable_gagliardoBilin_prod α (Set.Ioo (0 : ℝ) 1) u.cont φ.cont).congr ?_
    have hae1 : ∀ᵐ p ∂(μ₀.prod μ₀), U p.1 = (u.cont.toLp : ℝ → ℝ) p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        u.toHybridL2_ae_eq_restrict_Ioo
    have hae2 : ∀ᵐ p ∂(μ₀.prod μ₀), U p.2 = (u.cont.toLp : ℝ → ℝ) p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        u.toHybridL2_ae_eq_restrict_Ioo
    have hae3 : ∀ᵐ p ∂(μ₀.prod μ₀), Φ p.1 = (φ.cont.toLp : ℝ → ℝ) p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        φ.toHybridL2_ae_eq_restrict_Ioo
    have hae4 : ∀ᵐ p ∂(μ₀.prod μ₀), Φ p.2 = (φ.cont.toLp : ℝ → ℝ) p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        φ.toHybridL2_ae_eq_restrict_Ioo
    have hdiag_null : (μ₀.prod μ₀) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.prod_apply hS]
      have hzero : ∀ x : ℝ, μ₀ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
          ext y
          exact eq_comm
        rw [hpre]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le
      simp_rw [hzero]
      exact lintegral_zero
    have hne_prod : ∀ᵐ p ∂(μ₀.prod μ₀), p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa only [not_not] using hdiag_null
    filter_upwards [hae1, hae2, hae3, hae4, hne_prod] with p h1 h2 h3 h4 hne
    dsimp only [K, U, Φ]
    rw [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, ← h1, ← h2, ← h3, ← h4,
      hybridKernel_of_ne_div α hne, one_div_mul_eq_div]
  have hcd_int : ∀ k ∈ hybridDiscreteNodes N,
      IntegrableOn (fun x ↦ K (x, (k : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
    intro k hk
    refine (integrable_interface_fiber hk u φ).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      u.toHybridL2_ae_eq_restrict_Ioo, φ.toHybridL2_ae_eq_restrict_Ioo]
      with x hx hux hφx
    have hpos : 0 < (k : ℝ) - x :=
      natCast_sub_pos_of_mem_hybridDiscreteNodes hk (Set.Ioo_subset_Icc_self hx)
    have hne : x ≠ (k : ℝ) := fun heq ↦ by linarith
    dsimp only [K, U, Φ]
    rw [hybridKernel_of_ne_div α hne, one_div_mul_eq_div, hux, hφx,
      u.toHybridL2_natCast_of_mem hk, φ.toHybridL2_natCast_of_mem hk, abs_sub_comm x (k : ℝ)]
    have hmul : ((u.cont.toLp : ℝ → ℝ) x - u.coeff k) * ((φ.cont.toLp : ℝ → ℝ) x - φ.coeff k) =
        (u.coeff k - (u.cont.toLp : ℝ → ℝ) x) * (φ.coeff k - (φ.cont.toLp : ℝ → ℝ) x) := by ring
    rw [hmul]
  have hdc_int : ∀ k ∈ hybridDiscreteNodes N,
      IntegrableOn (fun y ↦ K ((k : ℝ), y)) (Set.Ioo (0 : ℝ) 1) volume := by
    intro k hk
    refine (hcd_int k hk).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [K, U, Φ]
    rw [hybridKernel_symm]
    have hmul : (U y - U (k : ℝ)) * (Φ y - Φ (k : ℝ)) =
        (U (k : ℝ) - U y) * (Φ (k : ℝ) - Φ y) := by ring
    rw [hmul]
  exact integrable_prod_hybridMeasure_iff.mpr ⟨hcc_int, hcd_int, hdc_int⟩

/-- Three-phase decomposition of the hybrid nonlocal bilinear form $\mathfrak{a}(u, \varphi)$
over $(\mathbb{T} \times \mathbb{T}, \mu \otimes \mu)$. -/
theorem hybridBilin_decomposition {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    hybridBilin α u φ =
      bilinCC α u.cont φ.cont + 2 * bilinCD α u φ + bilinDD α u.disc φ.disc := by
  let U : ℝ → ℝ := (u.toHybridL2 : ℝ → ℝ)
  let Φ : ℝ → ℝ := (φ.toHybridL2 : ℝ → ℝ)
  let K : ℝ × ℝ → ℝ :=
    fun p ↦ hybridKernel α p.1 p.2 * ((U p.1 - U p.2) * (Φ p.1 - Φ p.2))
  have hK_int : Integrable K ((hybridMeasure N).prod (hybridMeasure N)) :=
    integrable_hybridBilin_kernel α u φ
  have hsymm : ∀ x y : ℝ, K (x, y) = K (y, x) := by
    intro x y
    dsimp only [K]
    rw [hybridKernel_symm]
    have hmul : (U x - U y) * (Φ x - Φ y) = (U y - U x) * (Φ y - Φ x) := by ring
    rw [hmul]
  have hdiag : ∀ x : ℝ, K (x, x) = 0 := fun x ↦ by simp [K]
  rw [hybridBilin_def, integral_prod_hybridMeasure_symm_zero_diag hK_int hsymm hdiag,
    bilinCC_def, gagliardoBilin_real_eq_integral, bilinCD_eq_sum_nodes, bilinDD_eq_sum_nodes]
  congr 1
  · congr 1
    · refine integral_congr_ae ?_
      filter_upwards [u.toHybridL2_ae_eq_restrict_Ioo, φ.toHybridL2_ae_eq_restrict_Ioo]
        with x hux hφx
      refine integral_congr_ae ?_
      have hne_y : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), x ≠ y := by
        rw [ae_iff]
        have hset : {y : ℝ | ¬ x ≠ y} = {x} := by
          ext y
          simp [eq_comm]
        rw [hset]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le
      filter_upwards [u.toHybridL2_ae_eq_restrict_Ioo, φ.toHybridL2_ae_eq_restrict_Ioo, hne_y]
        with y huy hφy hne
      dsimp only [K, U, Φ]
      rw [hybridKernel_of_ne_div α hne, hux, huy, hφx, hφy, one_div_mul_eq_div]
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        u.toHybridL2_ae_eq_restrict_Ioo, φ.toHybridL2_ae_eq_restrict_Ioo]
        with x hx hux hφx
      have hpos : 0 < (k : ℝ) - x :=
        natCast_sub_pos_of_mem_hybridDiscreteNodes hk (Set.Ioo_subset_Icc_self hx)
      have hne : (k : ℝ) ≠ x := fun heq ↦ by linarith
      dsimp only [K, U, Φ]
      rw [hybridKernel_of_ne_div α hne, u.toHybridL2_natCast_of_mem hk,
        φ.toHybridL2_natCast_of_mem hk, hux, hφx, one_div_mul_eq_div]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp12 := Finset.mem_product.mp hp_mem.1
    have hne : (p.1 : ℝ) ≠ (p.2 : ℝ) := fun h ↦ hp_mem.2 (Nat.cast_injective h)
    dsimp only [K, U, Φ]
    rw [hybridKernel_of_ne_div α hne, u.toHybridL2_natCast_of_mem hp12.1,
      u.toHybridL2_natCast_of_mem hp12.2, φ.toHybridL2_natCast_of_mem hp12.1,
      φ.toHybridL2_natCast_of_mem hp12.2, one_div_mul_eq_div]

/-- Proposition 2.3 (`\label{prop:decomposition}`, `\eqref{eq:energy-decomposition}`): three-phase
decomposition of the hybrid nonlocal energy $\mathcal{E}_\alpha(u) = \mathcal{E}_{\mathrm{cc}}(v)
+ 2\mathcal{E}_{\mathrm{cd}}(v, a) + \mathcal{E}_{\mathrm{dd}}(a)$ from the product-measure
definition `\eqref{eq:def-energy}`. -/
theorem hybridEnergy_decomposition {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    hybridEnergy α u = energyCC α u.cont + 2 * energyCD α u + energyDD α u.disc := by
  rw [← hybridBilin_self, hybridBilin_decomposition, bilinCC_def, gagliardoBilin_self,
    ← energyCC_def, bilinCD_def, energyCD_def, bilinDD_def, energyDD_def]
  congr 1
  · congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1 with x
    rw [sq_abs, sq]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sq_abs, sq]

/-- Node-set form of Proposition 2.3 (`\label{prop:decomposition}`). -/
theorem hybridEnergy_decomposition_nodes {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    hybridEnergy α u =
      gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
        2 * (∑ k ∈ hybridDiscreteNodes N, ∫ x in Set.Ioo (0 : ℝ) 1,
          |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |(k : ℝ) - x| ^ (1 + 2 * α)) +
        ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
          |u.coeff p.1 - u.coeff p.2| ^ 2 / |(p.1 : ℝ) - (p.2 : ℝ)| ^ (1 + 2 * α) := by
  rw [hybridEnergy_decomposition, energyCC_def, energyCD_eq_sum_nodes, energyDD_eq_sum_nodes]

/-! ### 3. Interface estimate (Lemma 2.4) -/

/-- Lemma 2.4 (`\label{lem:interface-estimate}`, `\eqref{eq:interface-equivalence}`): two-sided
equivalence between the continuous-discrete interface energy $\mathcal{E}_{\mathrm{cd}}(v, a)$ and
$\sum_{k=2}^{N+1} \int_0^1 |a_k - v(x)|^2\,dx$ with explicit constants
$c_1 = (N + 1)^{-(1 + 2\alpha)} > 0$ and $c_2 = 1 > 0$. -/
theorem interface_estimate {N : ℕ} {α : ℝ} (hα : 0 < α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : HybridSpace N α,
      c₁ * (∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) ≤
        energyCD α u ∧
      energyCD α u ≤
        c₂ * (∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) := by
  refine ⟨((N : ℝ) + 1) ^ (-(1 + 2 * α)), Real.rpow_pos_of_pos (by positivity) _,
    1, zero_lt_one, fun u ↦ ?_⟩
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hterm : ∀ i : Fin N,
      ((N : ℝ) + 1) ^ (-(1 + 2 * α)) *
          (∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1,
          |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
          |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α)) ≤
        1 * ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 := by
    intro i
    have hsq_int : Integrable (fun x : ℝ ↦ |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀ := by
      have hlp : MemLp (fun x : ℝ ↦ u.disc i - (u.cont.toLp : ℝ → ℝ) x) 2 μ₀ :=
        (memLp_const _).sub (Lp.memLp u.cont.toLp)
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two] using
        hlp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hk := hybridNodeNat_mem_hybridDiscreteNodes i
    have hdiv_int : Integrable
        (fun x : ℝ ↦
          |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α)) μ₀ := by
      have hfib := integrable_interface_fiber hk u u
      refine hfib.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [u.coeff_hybridNodeNat i, natCast_hybridNodeNat, ← hybridNode_def, ← sq, sq_abs]
    have hlo_pt : ∀ᵐ x ∂μ₀,
        ((N : ℝ) + 1) ^ (-(1 + 2 * α)) * |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 ≤
          |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxIcc := Set.Ioo_subset_Icc_self hx
      have hpos : 0 < |hybridNode i - x| :=
        zero_lt_one.trans_le (one_le_abs_hybridNode_sub i hxIcc)
      have hle : |hybridNode i - x| ≤ (N : ℝ) + 1 := abs_hybridNode_sub_le i hxIcc
      have hrpow_le : |hybridNode i - x| ^ (1 + 2 * α) ≤ ((N : ℝ) + 1) ^ (1 + 2 * α) :=
        Real.rpow_le_rpow hpos.le hle (by linarith)
      have hinv_le : (((N : ℝ) + 1) ^ (1 + 2 * α))⁻¹ ≤ (|hybridNode i - x| ^ (1 + 2 * α))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hpos _) hrpow_le
      rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
    have hhi_pt : ∀ᵐ x ∂μ₀,
        |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode i - x| ^ (1 + 2 * α) ≤
          |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1 : 1 ≤ |hybridNode i - x| :=
        one_le_abs_hybridNode_sub i (Set.Ioo_subset_Icc_self hx)
      have hrpow : 1 ≤ |hybridNode i - x| ^ (1 + 2 * α) := Real.one_le_rpow h1 (by linarith)
      exact div_le_self (sq_nonneg _) hrpow
    refine ⟨?_, ?_⟩
    · rw [← integral_const_mul]
      exact integral_mono_ae (hsq_int.const_mul _) hdiv_int hlo_pt
    · rw [one_mul]
      exact integral_mono_ae hdiv_int hsq_int hhi_pt
  rw [energyCD_def, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hterm i).1, Finset.sum_le_sum fun i _ ↦ (hterm i).2⟩

/-- Node-set-indexed form of Lemma 2.4 (`\label{lem:interface-estimate}`). -/
theorem interface_estimate_nodes {N : ℕ} {α : ℝ} (hα : 0 < α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : HybridSpace N α,
      c₁ * (∑ k ∈ hybridDiscreteNodes N,
          ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2) ≤
        energyCD α u ∧
      energyCD α u ≤
        c₂ * (∑ k ∈ hybridDiscreteNodes N,
          ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2) := by
  rcases interface_estimate (N := N) hα with ⟨c₁, hc₁, c₂, hc₂, h⟩
  refine ⟨c₁, hc₁, c₂, hc₂, fun u ↦ ?_⟩
  have hsum : (∑ k ∈ hybridDiscreteNodes N,
        ∫ x in Set.Ioo (0 : ℝ) 1, |u.coeff k - (u.cont.toLp : ℝ → ℝ) x| ^ 2) =
      ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1, |u.disc i - (u.cont.toLp : ℝ → ℝ) x| ^ 2 := by
    rw [sum_hybridDiscreteNodes_eq_sum_fin]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [u.coeff_hybridNodeNat i]
  rw [hsum]
  exact h u

end Papers.arxiv_2603_14178
