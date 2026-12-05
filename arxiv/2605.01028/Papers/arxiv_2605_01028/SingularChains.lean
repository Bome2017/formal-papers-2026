module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Hulak, Arthur F. Ramos, Ruy J. G.
   B. de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in Lean 4: True Pullback, Bridges
   to mathlib4, and Chain-Level d^2=0", arXiv:2605.01028 (v1), https://arxiv.org/abs/2605.01028v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Papers.arxiv_2605_01028.SingularCubes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Smooth Singular Chains, Chain-Level Stokes, and $\partial^2 = 0$

Formalizes smooth singular $n$-chains `SingularChain` as formal $\mathbb{Z}$-linear combinations
(`SmoothSingularCube n m →₀ ℤ`) of smooth singular $n$-cubes in $\mathbb{R}^m$, the
codimension-$1$ boundary integral `bdryIntegralSingular` and boundary chain operators
`singularBoundarySingle`, `singularBoundary`, and `singularBoundaryHom`, linear chain integration
`integrateChain`, the boundary and chain-level singular Stokes theorems
(`stokes_singular_boundary`, `stokes_singular_chain`, `stokes_singular_chains`), and the chain
complex identity $\partial^2 = 0$ (`bdry_bdry_chain_zero`, `bdry_bdry_chain_zero_general`,
`bdry_bdry_integral_zero`) proved via a sign-reversing involution on the double-boundary index
set.

Verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry` or custom axioms.

## Main declarations

- **Singular chains and boundary operator**:
  `Papers.arxiv_2605_01028.SingularChain`,
  `Papers.arxiv_2605_01028.bdryIntegralSingular`,
  `Papers.arxiv_2605_01028.bdryIntegralSingular_def`,
  `Papers.arxiv_2605_01028.singularBoundarySingle`,
  `Papers.arxiv_2605_01028.singularBoundarySingle_def`,
  `Papers.arxiv_2605_01028.singularBoundary`,
  `Papers.arxiv_2605_01028.singularBoundary_def`,
  `Papers.arxiv_2605_01028.singularBoundary_single`,
  `Papers.arxiv_2605_01028.singularBoundary_add`,
  `Papers.arxiv_2605_01028.singularBoundary_smul`,
  `Papers.arxiv_2605_01028.singularBoundary_neg`,
  `Papers.arxiv_2605_01028.singularBoundary_zero`,
  `Papers.arxiv_2605_01028.singularBoundary_sub`,
  `Papers.arxiv_2605_01028.singularBoundary_sum`,
  `Papers.arxiv_2605_01028.singularBoundaryHom`,
  `Papers.arxiv_2605_01028.singularBoundaryHom_def`,
  `Papers.arxiv_2605_01028.singularBoundaryHom_apply`.
- **Chain integration and chain-level Stokes' theorem**:
  `Papers.arxiv_2605_01028.integrateChain`,
  `Papers.arxiv_2605_01028.integrateChain_def`,
  `Papers.arxiv_2605_01028.integrateChain_single`,
  `Papers.arxiv_2605_01028.integrateChain_add`,
  `Papers.arxiv_2605_01028.integrateChain_smul`,
  `Papers.arxiv_2605_01028.integrateChain_neg`,
  `Papers.arxiv_2605_01028.integrateChain_zero`,
  `Papers.arxiv_2605_01028.integrateChain_sub`,
  `Papers.arxiv_2605_01028.integrateChain_sum`,
  `Papers.arxiv_2605_01028.stokes_singular_boundary`,
  `Papers.arxiv_2605_01028.stokes_singular_chain`,
  `Papers.arxiv_2605_01028.stokes_singular_chains`.
- **Chain-level $\partial^2 = 0$**:
  `Papers.arxiv_2605_01028.neg_one_pow_pred`,
  `Papers.arxiv_2605_01028.bdry_bdry_chain_zero`,
  `Papers.arxiv_2605_01028.bdry_bdry_chain_zero_general`,
  `Papers.arxiv_2605_01028.bdry_bdry_integral_zero`.

## Source correspondence

Covers Section 2.5, Subsection 10.2, and the exponent-subtraction helper `neg_one_pow_pred` of
`main.tex` (`arXiv:2605.01028v1`):
- Section 2.5: `SingularChain`, `bdryIntegralSingular`,
  `singularBoundarySingle`, `singularBoundary`, `singularBoundaryHom`, `integrateChain`,
  `stokes_singular_boundary`,
  `stokes_singular_chain`, `stokes_singular_chains`.
- Subsection 10.2: `neg_one_pow_pred`,
  `bdry_bdry_chain_zero`, `bdry_bdry_chain_zero_general`,
  `bdry_bdry_integral_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01028

/-- A smooth singular $n$-chain in $\mathbb{R}^m$, defined as a formal $\mathbb{Z}$-linear
combination of smooth singular $n$-cubes. -/
abbrev SingularChain (n m : ℕ) : Type :=
  SmoothSingularCube n m →₀ ℤ

end Papers.arxiv_2605_01028

end

public section

namespace Papers.arxiv_2605_01028

open scoped ContDiff

/-! ### 1. Boundary Integral, Singular Boundary Operator, and Chain Integration (Section 2.5) -/

/-- Boundary integral of an $n$-form $\omega$ on $\mathbb{R}^m$ over the alternating faces of a
smooth singular $(n+1)$-cube $\sigma$. -/
noncomputable def bdryIntegralSingular {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
    (integrateForm (singularFace sigma i 1) omega -
      integrateForm (singularFace sigma i 0) omega)

/-- Definitional unfolding of `bdryIntegralSingular`. -/
theorem bdryIntegralSingular_def {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    bdryIntegralSingular sigma omega =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
        (integrateForm (singularFace sigma i 1) omega -
          integrateForm (singularFace sigma i 0) omega) := by
  rfl

/-- The singular boundary $\partial\sigma$ of a single smooth singular $(n+1)$-cube $\sigma$,
as a smooth singular $n$-chain. -/
noncomputable def singularBoundarySingle {n m : ℕ}
    (sigma : SmoothSingularCube (n + 1) m) : SingularChain n m :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    (Finsupp.single (singularFace sigma i 1) 1 -
      Finsupp.single (singularFace sigma i 0) 1)

/-- Definitional unfolding of `singularBoundarySingle`. -/
theorem singularBoundarySingle_def {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m) :
    singularBoundarySingle sigma =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (Finsupp.single (singularFace sigma i 1) 1 -
          Finsupp.single (singularFace sigma i 0) 1) := by
  rfl

/-- The singular boundary operator $\partial : C_{n+1}(\mathbb{R}^m) \to C_n(\mathbb{R}^m)$,
extending `singularBoundarySingle` $\mathbb{Z}$-linearly to formal chains. -/
noncomputable def singularBoundary {n m : ℕ} (c : SingularChain (n + 1) m) :
    SingularChain n m :=
  c.sum fun sigma k ↦ k • singularBoundarySingle sigma

/-- Definitional unfolding of `singularBoundary`. -/
theorem singularBoundary_def {n m : ℕ} (c : SingularChain (n + 1) m) :
    singularBoundary c = c.sum fun sigma k ↦ k • singularBoundarySingle sigma := by
  rfl

/-- Evaluation of `singularBoundary` on a single-cube chain `Finsupp.single sigma k`. -/
@[simp]
theorem singularBoundary_single {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m) (k : ℤ) :
    singularBoundary (Finsupp.single sigma k) = k • singularBoundarySingle sigma := by
  rw [singularBoundary_def, Finsupp.sum_single_index]
  simp

/-- Additivity of `singularBoundary`. -/
@[simp]
theorem singularBoundary_add {n m : ℕ} (c₁ c₂ : SingularChain (n + 1) m) :
    singularBoundary (c₁ + c₂) = singularBoundary c₁ + singularBoundary c₂ := by
  rw [singularBoundary_def, singularBoundary_def, singularBoundary_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun sigma k₁ k₂ ↦ ?_)
  rw [add_smul]

/-- Scalar compatibility of `singularBoundary` with $\mathbb{Z}$-scalar multiplication. -/
@[simp]
theorem singularBoundary_smul {n m : ℕ} (a : ℤ) (c : SingularChain (n + 1) m) :
    singularBoundary (a • c) = a • singularBoundary c := by
  rw [singularBoundary_def, singularBoundary_def,
    Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun sigma _ ↦ ?_
  rw [smul_eq_mul, mul_smul]

/-- Negation compatibility of `singularBoundary`. -/
@[simp]
theorem singularBoundary_neg {n m : ℕ} (c : SingularChain (n + 1) m) :
    singularBoundary (-c) = -singularBoundary c := by
  rw [← neg_one_smul ℤ c, singularBoundary_smul, neg_one_smul]

/-- Vanishing of `singularBoundary` on the zero singular chain. -/
@[simp]
theorem singularBoundary_zero {n m : ℕ} :
    singularBoundary (0 : SingularChain (n + 1) m) = 0 := by
  rw [singularBoundary_def, Finsupp.sum_zero_index]

/-- Subtraction compatibility of `singularBoundary`. -/
theorem singularBoundary_sub {n m : ℕ} (c₁ c₂ : SingularChain (n + 1) m) :
    singularBoundary (c₁ - c₂) = singularBoundary c₁ - singularBoundary c₂ := by
  rw [sub_eq_add_neg, singularBoundary_add, singularBoundary_neg, sub_eq_add_neg]

/-- The singular boundary operator packaged as an additive group homomorphism
$C_{n+1}(\mathbb{R}^m) \to^+ C_n(\mathbb{R}^m)$. -/
noncomputable def singularBoundaryHom {n m : ℕ} :
    SingularChain (n + 1) m →+ SingularChain n m where
  toFun := singularBoundary
  map_zero' := singularBoundary_zero
  map_add' := singularBoundary_add

/-- Definitional unfolding of `singularBoundaryHom`. -/
theorem singularBoundaryHom_def {n m : ℕ} :
    (singularBoundaryHom : SingularChain (n + 1) m →+ SingularChain n m) =
      ⟨⟨singularBoundary, singularBoundary_zero⟩, singularBoundary_add⟩ := by
  rfl

/-- Evaluation of `singularBoundaryHom`. -/
@[simp]
theorem singularBoundaryHom_apply {n m : ℕ} (c : SingularChain (n + 1) m) :
    singularBoundaryHom c = singularBoundary c := by
  rfl

/-- Distributivity of `singularBoundary` over finite sums of singular chains. -/
theorem singularBoundary_sum {n m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SingularChain (n + 1) m) :
    singularBoundary (∑ i ∈ s, f i) = ∑ i ∈ s, singularBoundary (f i) :=
  map_sum singularBoundaryHom f s

/-- Integral of a $d$-form $\omega$ on $\mathbb{R}^m$ over a smooth singular $d$-chain `c`,
extending `integrateForm` $\mathbb{Z}$-linearly. -/
noncomputable def integrateChain {d m : ℕ} (c : SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) : ℝ :=
  c.sum fun sigma k ↦ (k : ℝ) * integrateForm sigma omega

/-- Definitional unfolding of `integrateChain`. -/
theorem integrateChain_def {d m : ℕ} (c : SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain c omega =
      c.sum fun sigma k ↦ (k : ℝ) * integrateForm sigma omega := by
  rfl

/-- Evaluation of `integrateChain` on a single-cube chain `Finsupp.single sigma k`. -/
@[simp]
theorem integrateChain_single {d m : ℕ} (sigma : SmoothSingularCube d m) (k : ℤ)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (Finsupp.single sigma k) omega =
      (k : ℝ) * integrateForm sigma omega := by
  rw [integrateChain_def, Finsupp.sum_single_index]
  simp

/-- Additivity of `integrateChain` in the singular chain argument. -/
@[simp]
theorem integrateChain_add {d m : ℕ} (c₁ c₂ : SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (c₁ + c₂) omega =
      integrateChain c₁ omega + integrateChain c₂ omega := by
  rw [integrateChain_def, integrateChain_def, integrateChain_def]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun sigma k₁ k₂ ↦ ?_)
  push_cast
  ring

/-- Scalar compatibility of `integrateChain` with $\mathbb{Z}$-scalar multiplication. -/
@[simp]
theorem integrateChain_smul {d m : ℕ} (a : ℤ) (c : SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (a • c) omega = (a : ℝ) * integrateChain c omega := by
  rw [integrateChain_def, integrateChain_def,
    Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun sigma _ ↦ ?_
  simp only [smul_eq_mul, Int.cast_mul]
  ring

/-- Negation compatibility of `integrateChain` in the singular chain argument. -/
@[simp]
theorem integrateChain_neg {d m : ℕ} (c : SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (-c) omega = -integrateChain c omega := by
  rw [← neg_one_smul ℤ c, integrateChain_smul]
  simp

/-- Vanishing of `integrateChain` on the zero singular chain. -/
@[simp]
theorem integrateChain_zero {d m : ℕ}
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (0 : SingularChain d m) omega = 0 := by
  rw [integrateChain_def, Finsupp.sum_zero_index]

/-- Subtraction compatibility of `integrateChain` in the singular chain argument. -/
theorem integrateChain_sub {d m : ℕ} (c₁ c₂ : SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (c₁ - c₂) omega =
      integrateChain c₁ omega - integrateChain c₂ omega := by
  rw [sub_eq_add_neg, integrateChain_add, integrateChain_neg, sub_eq_add_neg]

/-- Distributivity of `integrateChain` over finite sums of singular chains. -/
theorem integrateChain_sum {d m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SingularChain d m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin d]→L[ℝ] ℝ) :
    integrateChain (∑ i ∈ s, f i) omega = ∑ i ∈ s, integrateChain (f i) omega := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, integrateChain_add, ih, Finset.sum_insert hi]

/-! ### 2. Boundary and Chain-Level Singular Stokes' Theorems (Section 2.5) -/

/-- Stokes' theorem for the singular boundary integral: for any smooth singular $(n+1)$-cube
$\sigma$ and globally $C^\infty$ $n$-form $\omega$, $\int_{\partial\sigma}\omega = \int_\sigma
\mathrm{d}\omega$. -/
theorem stokes_singular_boundary {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega) :
    bdryIntegralSingular sigma omega = integrateForm sigma (fun y ↦ extDeriv omega y) := by
  rw [bdryIntegralSingular_def]
  exact (singularStokes sigma omega homega).symm

/-- Stokes' theorem for the formal boundary chain of a single smooth singular $(n+1)$-cube
$\sigma$. -/
theorem stokes_singular_chain {n m : ℕ} (sigma : SmoothSingularCube (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega) :
    integrateChain (singularBoundarySingle sigma) omega =
      integrateForm sigma (fun y ↦ extDeriv omega y) := by
  rw [singularBoundarySingle_def, integrateChain_sum]
  have h :
      (∑ i : Fin (n + 1), integrateChain
          (((-1 : ℤ) ^ (i : ℕ)) •
            (Finsupp.single (singularFace sigma i 1) 1 -
              Finsupp.single (singularFace sigma i 0) 1)) omega) =
        bdryIntegralSingular sigma omega := by
    rw [bdryIntegralSingular_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [integrateChain_smul, integrateChain_sub, integrateChain_single,
      Int.cast_pow, Int.cast_neg, Int.cast_one, one_mul]
  rw [h]
  exact stokes_singular_boundary sigma omega homega

/-- Chain-level Stokes' theorem for smooth singular $(n+1)$-chains: for any singular chain
$c \in C_{n+1}(\mathbb{R}^m)$ and globally $C^\infty$ $n$-form $\omega$ on $\mathbb{R}^m$,
$\int_{\partial c} \omega = \int_c \mathrm{d}\omega$. -/
theorem stokes_singular_chains {n m : ℕ} (c : SingularChain (n + 1) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (homega : ContDiff ℝ ∞ omega) :
    integrateChain (singularBoundary c) omega =
      integrateChain c (fun y ↦ extDeriv omega y) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add sigma k c' _ _ ih =>
    simp only [singularBoundary_add, singularBoundary_single, integrateChain_add,
      integrateChain_smul, stokes_singular_chain sigma omega homega, integrateChain_single, ih]

/-! ### 3. Chain Complex Identity $\partial^2 = 0$ (Subsection 10.2) -/

/-- Sign-exponent identity avoiding truncated natural-number subtraction for `ring` normalization:
for $n > 0$, $(-1)^{n-1} = -((-1)^n)$. -/
theorem neg_one_pow_pred (n : ℕ) (hn : 0 < n) :
    (-1 : ℤ) ^ (n - 1) = -((-1 : ℤ) ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  ring

/-- Chain-complex identity $\partial(\partial\sigma) = 0$ for any smooth singular $(n+2)$-cube
$\sigma$, proved via a sign-reversing fixed-point-free involution on
$\mathrm{Fin}(n+2) \times \mathrm{Fin}(n+1)$. -/
theorem bdry_bdry_chain_zero {n m : ℕ} (sigma : SmoothSingularCube (n + 2) m) :
    singularBoundary (singularBoundarySingle sigma) = 0 := by
  rw [singularBoundarySingle_def, singularBoundary_sum]
  simp only [singularBoundary_smul, singularBoundary_sub, singularBoundary_single, one_smul]
  have hexpand :
      (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          (singularBoundarySingle (singularFace sigma i 1) -
            singularBoundarySingle (singularFace sigma i 0))) =
        ∑ p : Fin (n + 2) × Fin (n + 1),
          ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
            ((Finsupp.single (singularFace (singularFace sigma p.1 1) p.2 1) 1 -
                Finsupp.single (singularFace (singularFace sigma p.1 1) p.2 0) 1) -
              (Finsupp.single (singularFace (singularFace sigma p.1 0) p.2 1) 1 -
                Finsupp.single (singularFace (singularFace sigma p.1 0) p.2 0) 1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [singularBoundarySingle_def, ← Finset.sum_sub_distrib, ← smul_sub,
      Finset.smul_sum, smul_smul]
  rw [hexpand]
  let g : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) := fun p ↦
    if hij : (p.1 : ℕ) ≤ (p.2 : ℕ) then
      (p.2.succ, ⟨p.1.val, lt_of_le_of_lt hij p.2.isLt⟩)
    else
      (p.2.castSucc, p.1.pred (fun h0 ↦ hij (by simp [h0])))
  have hg_le (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : (i : ℕ) ≤ (j : ℕ)) :
      g (i, j) = (j.succ, ⟨i.val, lt_of_le_of_lt hij j.isLt⟩) := by
    simp [g, hij]
  have hg_gt (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : ¬ (i : ℕ) ≤ (j : ℕ)) :
      g (i, j) = (j.castSucc, i.pred (fun h0 ↦ hij (by simp [h0]))) := by
    simp [g, hij]
  refine Finset.sum_ninvolution g (fun p ↦ ?_) (fun p _ ↦ ?_)
    (fun _ ↦ Finset.mem_univ _) (fun p ↦ ?_)
  · rcases p with ⟨i, j⟩
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · rw [hg_le i j hij]
      have h11 := singularFace_comp sigma i j hij 1 1
      have h10 := singularFace_comp sigma i j hij 1 0
      have h01 := singularFace_comp sigma i j hij 0 1
      have h00 := singularFace_comp sigma i j hij 0 0
      rw [h11, h10, h01, h00]
      have hsign :
          (-1 : ℤ) ^ (j.succ : ℕ) *
              (-1 : ℤ) ^ ((⟨i.val, lt_of_le_of_lt hij j.isLt⟩ : Fin (n + 1)) : ℕ) =
            -((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (j : ℕ)) := by
        simp only [Fin.val_succ, pow_succ]
        ring
      rw [hsign]
      set a₁₁ := Finsupp.single
        (singularFace (singularFace sigma j.succ 1) ⟨i.val, lt_of_le_of_lt hij j.isLt⟩ 1) (1 : ℤ)
      set a₀₁ := Finsupp.single
        (singularFace (singularFace sigma j.succ 0) ⟨i.val, lt_of_le_of_lt hij j.isLt⟩ 1) (1 : ℤ)
      set a₁₀ := Finsupp.single
        (singularFace (singularFace sigma j.succ 1) ⟨i.val, lt_of_le_of_lt hij j.isLt⟩ 0) (1 : ℤ)
      set a₀₀ := Finsupp.single
        (singularFace (singularFace sigma j.succ 0) ⟨i.val, lt_of_le_of_lt hij j.isLt⟩ 0) (1 : ℤ)
      have hrearr : (a₁₁ - a₀₁) - (a₁₀ - a₀₀) = (a₁₁ - a₁₀) - (a₀₁ - a₀₀) := by abel
      rw [hrearr, neg_smul, add_neg_cancel]
    · rw [hg_gt i j hij]
      have hi0 : i ≠ 0 := fun h0 ↦ hij (by simp [h0])
      have hipos : 0 < (i : ℕ) := Fin.pos_of_ne_zero hi0
      have hji : (j.castSucc : ℕ) ≤ (i.pred hi0 : ℕ) := by
        simp only [Fin.val_castSucc, Fin.val_pred]
        omega
      have hsucc : (i.pred hi0).succ = i := Fin.succ_pred i hi0
      have hcast :
          (⟨(j.castSucc : ℕ), lt_of_le_of_lt hji (i.pred hi0).isLt⟩ : Fin (n + 1)) = j := by
        ext
        simp
      have h11 := singularFace_comp sigma j.castSucc (i.pred hi0) hji 1 1
      have h10 := singularFace_comp sigma j.castSucc (i.pred hi0) hji 1 0
      have h01 := singularFace_comp sigma j.castSucc (i.pred hi0) hji 0 1
      have h00 := singularFace_comp sigma j.castSucc (i.pred hi0) hji 0 0
      rw [hsucc, hcast] at h11 h10 h01 h00
      rw [h11, h10, h01, h00]
      have hsign :
          (-1 : ℤ) ^ (j.castSucc : ℕ) * (-1 : ℤ) ^ (i.pred hi0 : ℕ) =
            -((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (j : ℕ)) := by
        simp only [Fin.val_castSucc, Fin.val_pred, neg_one_pow_pred (i : ℕ) hipos]
        ring
      rw [hsign]
      set a₁₁ := Finsupp.single (singularFace (singularFace sigma i 1) j 1) (1 : ℤ)
      set a₁₀ := Finsupp.single (singularFace (singularFace sigma i 1) j 0) (1 : ℤ)
      set a₀₁ := Finsupp.single (singularFace (singularFace sigma i 0) j 1) (1 : ℤ)
      set a₀₀ := Finsupp.single (singularFace (singularFace sigma i 0) j 0) (1 : ℤ)
      have hrearr : (a₁₁ - a₁₀) - (a₀₁ - a₀₀) = (a₁₁ - a₀₁) - (a₁₀ - a₀₀) := by abel
      rw [hrearr, neg_smul, add_neg_cancel]
  · rcases p with ⟨i, j⟩
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · rw [hg_le i j hij]
      intro heq
      have hval := congrArg (fun x : Fin (n + 2) × Fin (n + 1) ↦ (x.1 : ℕ)) heq
      dsimp only at hval
      simp only [Fin.val_succ] at hval
      omega
    · rw [hg_gt i j hij]
      intro heq
      have hval := congrArg (fun x : Fin (n + 2) × Fin (n + 1) ↦ (x.1 : ℕ)) heq
      dsimp only at hval
      simp only [Fin.val_castSucc] at hval
      omega
  · rcases p with ⟨i, j⟩
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · rw [hg_le i j hij]
      have hnot : ¬ ((j.succ : ℕ) ≤
          ((⟨i.val, lt_of_le_of_lt hij j.isLt⟩ : Fin (n + 1)) : ℕ)) := by
        simp only [Fin.val_succ]
        omega
      rw [hg_gt _ _ hnot]
      ext <;> simp
    · rw [hg_gt i j hij]
      have hi0 : i ≠ 0 := fun h0 ↦ hij (by simp [h0])
      have hle : (j.castSucc : ℕ) ≤ (i.pred hi0 : ℕ) := by
        simp only [Fin.val_castSucc, Fin.val_pred]
        omega
      rw [hg_le _ _ hle]
      ext
      · simp
      · simp

/-- Chain-complex identity $\partial(\partial c) = 0$ for any smooth singular $(n+2)$-chain
$c \in C_{n+2}(\mathbb{R}^m)$. -/
theorem bdry_bdry_chain_zero_general {n m : ℕ} (c : SingularChain (n + 2) m) :
    singularBoundary (singularBoundary c) = 0 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add sigma k c' _ _ ih =>
    simp only [singularBoundary_add, singularBoundary_single, singularBoundary_smul,
      bdry_bdry_chain_zero sigma, smul_zero, zero_add, ih]

/-- Vanishing of the integral of any $n$-form $\omega$ over the double boundary
$\partial(\partial\sigma)$ of a smooth singular $(n+2)$-cube $\sigma$. -/
theorem bdry_bdry_integral_zero {n m : ℕ} (sigma : SmoothSingularCube (n + 2) m)
    (omega : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin n]→L[ℝ] ℝ) :
    integrateChain (singularBoundary (singularBoundarySingle sigma)) omega = 0 := by
  rw [bdry_bdry_chain_zero sigma, integrateChain_zero]

end Papers.arxiv_2605_01028

end
