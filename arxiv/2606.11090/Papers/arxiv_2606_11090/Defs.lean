module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "A short proof of a
   quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
   $\mathbb{C}$: A simple human exposition", arXiv:2606.11090 (v2),
   https://arxiv.org/abs/2606.11090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.NormNum

/-!
# Determinantal and Border Determinantal Complexity Models, Power Sums, and Slice Systems

This file formalizes the core definitions and foundational inequalities from Section 1
(`\label{sec:introduction}`) and Section 3 (`\label{sec:points}`) of Karthik Sheshadri,
*"A short proof of a quadratic lower bound on the border determinantal complexity of
$x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition"* (`arXiv:2606.11090v2`):

1. **Affine-linear matrix pencils and determinantal representations (Section 1, Equation (1))**:
   - `affinePencil` and `affinePencilEval`: $A(x) = A_0 + \sum_{i=1}^N x_i A_i$.
   - `HasDetRep` and `detComplexity`: canonical aliases for upstream
     `Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation` and
     `Cslib.Circuits.Arithmetic.determinantalComplexity` (`\dc(f)` in `ℕ∞`), bridged 1-to-1 with
     `affinePencil` via `hasDetRep_iff_exists_affinePencil`.
   - `HasSymmDetRep` and `symmDetComplexity`: transpose-symmetric determinantal representations and
     symmetric determinantal complexity `\sdc(f)` in `ℕ∞`, bridged 1-to-1 with symmetric
     `affinePencil` via `hasSymmDetRep_iff_exists_affinePencil`.
   - `HasBorderDetRep`, `borderDetComplexity`, `HasBorderSymmDetRep`, and
     `borderSymmDetComplexity`: coefficientwise limit approximation models `\bdc(f)` and `\bsdc(f)`
     in `ℕ∞`, together with `\bdc(f) ≤ \dc(f)`, `\bsdc(f) ≤ \sdc(f)`, `\dc(f) ≤ \sdc(f)`,
     `\bdc(f) ≤ \bsdc(f)`, and preservation of the degree bound `\deg(f) ≤ m` under coefficientwise
     limits (`totalDegree_le_of_hasBorderDetRep`).
2. **Diagonal and Fermat power sums**:
   - `diagonalPowerSum` ($F_{N,d} = \sum_{i=1}^N x_i^d$) and `fermatPowerSum`
     ($F_n = \sum_{i=1}^n x_i^n$), homogeneity, partial derivatives, total degree, and the
     elementary degree lower bound `n ≤ \bdc(F_n) ≤ \dc(F_n)`.
3. **The power-sum derivative-slice polynomial system (Section 3, Equation (3))**:
   - `fermatAlpha` ($\alpha = 2^{-(n-1)}$), `derivDiffPoly` ($P_i(f) = \partial_i f - \alpha
     \partial_{N-1} f$), `sliceSystemPoly` and `sliceSystemMap` ($\Phi_f(x)$), `sliceJacobiMatrix`,
     `IsSimpleSliceSolution`, and `IsSmoothZero`.
-/

public section

namespace Papers.arxiv_2606_11090

open Matrix MvPolynomial

/-! ### 1. Affine-linear matrix pencils and exact determinantal complexity -/

section PencilsAndExactComplexity

variable {K : Type*} [CommRing K] {σ : Type*} {N m : ℕ}

/-- The affine-linear matrix pencil $A(X) = A_0 + \sum_{i=0}^{N-1} X_i A_i$ with entries in
`MvPolynomial (Fin N) K` (Equation (1), `main.tex:84`). -/
noncomputable def affinePencil (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin N) K) :=
  A₀.map MvPolynomial.C +
    ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) K) • (A i).map MvPolynomial.C

@[simp]
theorem affinePencil_apply (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) (r c : Fin m) :
    affinePencil A₀ A r c =
      MvPolynomial.C (A₀ r c) + ∑ i : Fin N, MvPolynomial.X i * MvPolynomial.C (A i r c) := by
  simp [affinePencil, Matrix.sum_apply]

/-- Evaluation $A(x) = A_0 + \sum_{i=0}^{N-1} x_i A_i$ of an affine-linear matrix pencil at
`x : Fin N → K`. -/
def affinePencilEval (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) (x : Fin N → K) :
    Matrix (Fin m) (Fin m) K :=
  A₀ + ∑ i : Fin N, x i • A i

@[simp]
theorem affinePencilEval_apply (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) (x : Fin N → K) (r c : Fin m) :
    affinePencilEval A₀ A x r c = A₀ r c + ∑ i : Fin N, x i * A i r c := by
  simp [affinePencilEval, Matrix.sum_apply]

@[simp]
theorem map_eval_affinePencil (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) (x : Fin N → K) :
    (affinePencil A₀ A).map (MvPolynomial.eval x) = affinePencilEval A₀ A x := by
  ext r c
  simp

@[simp]
theorem eval_det_affinePencil (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) (x : Fin N → K) :
    MvPolynomial.eval x (affinePencil A₀ A).det = (affinePencilEval A₀ A x).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_eval_affinePencil]

/-- If `A₀` and all `A i` are transpose-symmetric, then `affinePencil A₀ A` is symmetric. -/
theorem IsSymm.affinePencil {A₀ : Matrix (Fin m) (Fin m) K}
    {A : Fin N → Matrix (Fin m) (Fin m) K} (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm) :
    (affinePencil A₀ A).IsSymm := by
  ext r c
  simp [hA₀.apply, fun i ↦ (hA i).apply]

/-- If `A₀` and all `A i` are transpose-symmetric, then `affinePencilEval A₀ A x` is symmetric. -/
theorem IsSymm.affinePencilEval {A₀ : Matrix (Fin m) (Fin m) K}
    {A : Fin N → Matrix (Fin m) (Fin m) K} (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm)
    (x : Fin N → K) :
    (affinePencilEval A₀ A x).IsSymm := by
  ext r c
  simp [hA₀.apply, fun i ↦ (hA i).apply]

/-- Every generator `X i` has total degree at most `1`. -/
theorem totalDegree_X_le_one (i : σ) :
    (X i : MvPolynomial σ K).totalDegree ≤ 1 := by
  rw [totalDegree, Finset.sup_le_iff]
  intro s hs
  rw [X] at hs
  have hs1 : s = Finsupp.single i 1 := Finset.mem_singleton.mp (support_monomial_subset hs)
  subst hs1
  simp

/-- Every entry of `affinePencil A₀ A` has total degree at most `1`. -/
theorem totalDegree_affinePencil_apply_le (A₀ : Matrix (Fin m) (Fin m) K)
    (A : Fin N → Matrix (Fin m) (Fin m) K) (r c : Fin m) :
    (affinePencil A₀ A r c).totalDegree ≤ 1 := by
  rw [affinePencil_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine (totalDegree_finsetSum_le fun i _ ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_
    simpa using totalDegree_X_le_one (K := K) i

private lemma eq_C_add_sum_X_mul_C_of_totalDegree_le_one {p : MvPolynomial (Fin N) K}
    (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ i : Fin N, X i * C (p.coeff (Finsupp.single i 1)) := by
  ext s
  have hadd :
      (C (p.coeff 0) + ∑ i : Fin N, X i * C (p.coeff (Finsupp.single i 1))).coeff s =
        (C (p.coeff 0) : MvPolynomial (Fin N) K).coeff s +
          (∑ i : Fin N, X i * C (p.coeff (Finsupp.single i 1))).coeff s :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) s
  rw [hadd, coeff_C, coeff_sum]
  have hterm :
      ∀ i : Fin N, (X i * C (p.coeff (Finsupp.single i 1))).coeff s =
        if Finsupp.single i 1 = s then p.coeff (Finsupp.single i 1) else 0 := fun i ↦ by
    rw [mul_comm, C_mul_X_eq_monomial, coeff_monomial]
  simp_rw [hterm]
  by_cases hs0 : s = 0
  · subst hs0
    simp only [↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    have hne : Finsupp.single i 1 ≠ (0 : Fin N →₀ ℕ) := by
      intro h
      have hi := DFunLike.congr_fun h i
      simp at hi
    simp [hne]
  · have h0s : (0 : Fin N →₀ ℕ) ≠ s := Ne.symm hs0
    simp only [h0s, ↓reduceIte, zero_add]
    by_cases hdeg : s.sum (fun _ k ↦ k) ≤ 1
    · have hex : ∃ i₀ : Fin N, s i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hs0
        ext i
        exact hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have hsum_fin : (∑ j : Fin N, s j) ≤ 1 := by
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
      have hsi₀ : s i₀ = 1 := by
        have hle : s i₀ ≤ ∑ j : Fin N, s j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j)) (Finset.mem_univ i₀)
        omega
      have hs_eq : Finsupp.single i₀ 1 = s := by
        refine Finsupp.ext fun j ↦ ?_
        by_cases hj : j = i₀
        · subst hj
          simp [hsi₀]
        · rw [Finsupp.single_eq_of_ne hj]
          have hpair : s i₀ + s j ≤ ∑ k : Fin N, s k := by
            rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)]
            have hj_mem : j ∈ Finset.univ.erase i₀ :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            have hle' : s j ≤ ∑ k ∈ Finset.univ.erase i₀, s k :=
              Finset.single_le_sum (fun k _ ↦ Nat.zero_le (s k)) hj_mem
            omega
          omega
      rw [Finset.sum_eq_single i₀]
      · simp [hs_eq]
      · intro j _ hji₀
        have hne : Finsupp.single j 1 ≠ s := by
          intro hjs
          rw [← hs_eq] at hjs
          have h1 := DFunLike.congr_fun hjs j
          simp [Finsupp.single_eq_of_ne hji₀] at h1
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ i₀)).elim
    · have hnot_supp : s ∉ p.support := by
        intro hmem
        exact hdeg ((Finset.le_sup (f := fun t : Fin N →₀ ℕ ↦ t.sum fun _ k ↦ k) hmem).trans hp)
      rw [notMem_support_iff.mp hnot_supp, eq_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Finsupp.single i 1 ≠ s := by
        intro his
        rw [← his] at hdeg
        simp at hdeg
      simp [hne]

/-- Canonical upstream alias: `f` has an ordinary affine-linear determinantal representation of
size `m` (`Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation`). -/
public abbrev HasDetRep (f : MvPolynomial σ K) (m : ℕ) : Prop :=
  Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation f m

/-- Canonical upstream alias: the ordinary determinantal complexity `\dc(f) : ℕ∞`
(`Cslib.Circuits.Arithmetic.determinantalComplexity`). -/
public noncomputable abbrev detComplexity (f : MvPolynomial σ K) : ℕ∞ :=
  Cslib.Circuits.Arithmetic.determinantalComplexity f

/-- Equivalence between `HasDetRep f m` and the affine-linear pencil decomposition
$f = \det(A_0 + \sum_i X_i A_i)$ (Equation (1), `main.tex:82-88`). -/
theorem hasDetRep_iff_exists_affinePencil {f : MvPolynomial (Fin N) K} {m : ℕ} :
    HasDetRep f m ↔
      ∃ (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K),
        f = (affinePencil A₀ A).det := by
  constructor
  · rintro ⟨M, hdeg, hdet⟩
    refine ⟨Matrix.of fun r c ↦ (M r c).coeff 0,
      fun i ↦ Matrix.of fun r c ↦ (M r c).coeff (Finsupp.single i 1), ?_⟩
    rw [← hdet]
    congr 1
    refine Matrix.ext fun r c ↦ ?_
    simpa [affinePencil_apply] using eq_C_add_sum_X_mul_C_of_totalDegree_le_one (hdeg r c)
  · rintro ⟨A₀, A, rfl⟩
    exact ⟨affinePencil A₀ A, totalDegree_affinePencil_apply_le A₀ A, rfl⟩

/-- A polynomial `f : MvPolynomial σ K` has a transpose-symmetric determinantal representation of
size `m` if `f = A.det` for a transpose-symmetric `m × m` matrix `A` with entries of total degree
at most `1` (`main.tex:137-140`). -/
@[expose] def HasSymmDetRep (f : MvPolynomial σ K) (m : ℕ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K),
    A.IsSymm ∧ (∀ i j, (A i j).totalDegree ≤ 1) ∧ A.det = f

/-- Equivalence between `HasSymmDetRep f m` on `Fin N` and the symmetric affine-linear pencil
decomposition $f = \det(A_0 + \sum_i X_i A_i)$ with $A_0^{\mathsf T} = A_0$ and
$A_i^{\mathsf T} = A_i$. -/
theorem hasSymmDetRep_iff_exists_affinePencil {f : MvPolynomial (Fin N) K} {m : ℕ} :
    HasSymmDetRep f m ↔
      ∃ (A₀ : Matrix (Fin m) (Fin m) K) (A : Fin N → Matrix (Fin m) (Fin m) K),
        A₀.IsSymm ∧ (∀ i : Fin N, (A i).IsSymm) ∧ f = (affinePencil A₀ A).det := by
  constructor
  · rintro ⟨M, hsymm, hdeg, hdet⟩
    refine ⟨Matrix.of fun r c ↦ (M r c).coeff 0,
      fun i ↦ Matrix.of fun r c ↦ (M r c).coeff (Finsupp.single i 1), ?_, fun i ↦ ?_, ?_⟩
    · ext r c
      simp [hsymm.apply r c]
    · ext r c
      simp [hsymm.apply r c]
    · rw [← hdet]
      congr 1
      refine Matrix.ext fun r c ↦ ?_
      simpa [affinePencil_apply] using eq_C_add_sum_X_mul_C_of_totalDegree_le_one (hdeg r c)
  · rintro ⟨A₀, A, hA₀, hA, rfl⟩
    exact ⟨affinePencil A₀ A, IsSymm.affinePencil hA₀ hA,
      totalDegree_affinePencil_apply_le A₀ A, rfl⟩

/-- Every symmetric determinantal representation is an ordinary determinantal representation of the
same size. -/
theorem HasSymmDetRep.hasDetRep {f : MvPolynomial σ K} {m : ℕ} (h : HasSymmDetRep f m) :
    HasDetRep f m := by
  rcases h with ⟨A, -, hdeg, hdet⟩
  exact ⟨A, hdeg, hdet⟩

/-- The symmetric determinantal complexity `\sdc(f) : ℕ∞`, defined as the infimum of `m : ℕ` over
all transpose-symmetric determinantal representations of `f` (`⊤` if none exists). -/
noncomputable def symmDetComplexity (f : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasSymmDetRep f m), (m : ℕ∞)

/-- Any symmetric determinantal representation of size `m` bounds `symmDetComplexity f ≤ m`. -/
theorem symmDetComplexity_le {f : MvPolynomial σ K} {m : ℕ} (h : HasSymmDetRep f m) :
    symmDetComplexity f ≤ m := by
  unfold symmDetComplexity
  exact iInf₂_le m h

/-- Characterization of `k ≤ symmDetComplexity f`. -/
theorem le_symmDetComplexity_iff {f : MvPolynomial σ K} {k : ℕ∞} :
    k ≤ symmDetComplexity f ↔ ∀ m, HasSymmDetRep f m → k ≤ m := by
  unfold symmDetComplexity
  exact le_iInf₂_iff

/-- Ordinary determinantal complexity is at most symmetric determinantal complexity
(`\dc(f) ≤ \sdc(f)`). -/
theorem detComplexity_le_symmDetComplexity (f : MvPolynomial σ K) :
    detComplexity f ≤ symmDetComplexity f := by
  exact le_symmDetComplexity_iff.mpr fun _ hm ↦
    Cslib.Circuits.Arithmetic.determinantalComplexity_le hm.hasDetRep

/-- The determinant of an `m × m` matrix whose entries have total degree at most `1` has total
degree at most `m` (`main.tex:92-93`). -/
theorem totalDegree_le_of_hasDetRep {f : MvPolynomial σ K} {m : ℕ} (h : HasDetRep f m) :
    f.totalDegree ≤ m := by
  rcases h with ⟨A, hdeg, rfl⟩
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun π _ ↦ (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : K →+* MvPolynomial σ K), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    (∑ i : Fin m, (A (π i) i).totalDegree) ≤ ∑ _i : Fin m, 1 :=
      Finset.sum_le_sum fun i _ ↦ hdeg (π i) i
    _ = m := by simp

end PencilsAndExactComplexity

/-! ### 2. Border determinantal and border symmetric determinantal complexity -/

section BorderComplexity

variable {K : Type*} [CommRing K] [TopologicalSpace K] {σ : Type*}

/-- A polynomial `f : MvPolynomial σ K` has a border determinantal representation of size `m` if
there exists a sequence of polynomials `seq : ℕ → MvPolynomial σ K`, each admitting a size-`m`
determinantal representation, converging coefficient by coefficient to `f` (`main.tex:120-124`). -/
@[expose] def HasBorderDetRep (f : MvPolynomial σ K) (m : ℕ) : Prop :=
  ∃ seq : ℕ → MvPolynomial σ K,
    (∀ j : ℕ, HasDetRep (seq j) m) ∧
      ∀ α : σ →₀ ℕ, Filter.Tendsto (fun j ↦ (seq j).coeff α) Filter.atTop (nhds (f.coeff α))

/-- Every exact determinantal representation of size `m` is a border determinantal representation
of size `m` via the constant sequence. -/
theorem HasDetRep.hasBorderDetRep {f : MvPolynomial σ K} {m : ℕ} (h : HasDetRep f m) :
    HasBorderDetRep f m := by
  exact ⟨fun _ ↦ f, fun _ ↦ h, fun _ ↦ tendsto_const_nhds⟩

/-- The border determinantal complexity `\bdc(f) : ℕ∞`, defined as the infimum of `m : ℕ` over all
border determinantal representations of `f` (`main.tex:120-124`). -/
noncomputable def borderDetComplexity (f : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasBorderDetRep f m), (m : ℕ∞)

/-- Any border determinantal representation of size `m` bounds `borderDetComplexity f ≤ m`. -/
theorem borderDetComplexity_le {f : MvPolynomial σ K} {m : ℕ} (h : HasBorderDetRep f m) :
    borderDetComplexity f ≤ m := by
  unfold borderDetComplexity
  exact iInf₂_le m h

/-- Characterization of `k ≤ borderDetComplexity f`. -/
theorem le_borderDetComplexity_iff {f : MvPolynomial σ K} {k : ℕ∞} :
    k ≤ borderDetComplexity f ↔ ∀ m, HasBorderDetRep f m → k ≤ m := by
  unfold borderDetComplexity
  exact le_iInf₂_iff

/-- Whenever `borderDetComplexity f ≠ ⊤`, it is attained by some finite `m : ℕ` with
`HasBorderDetRep f m`. -/
theorem exists_hasBorderDetRep_eq_of_ne_top {f : MvPolynomial σ K}
    (hne : borderDetComplexity f ≠ ⊤) :
    ∃ m : ℕ, HasBorderDetRep f m ∧ (m : ℕ∞) = borderDetComplexity f := by
  have hex : ∃ m : ℕ, HasBorderDetRep f m := by
    by_contra hno
    push Not at hno
    apply hne
    simp [borderDetComplexity, hno]
  have : Nonempty {m : ℕ // HasBorderDetRep f m} := nonempty_subtype.mpr hex
  obtain ⟨⟨m, hm⟩, hmin⟩ :=
    ENat.exists_eq_iInf fun m : {m : ℕ // HasBorderDetRep f m} ↦ (m.1 : ℕ∞)
  refine ⟨m, hm, hmin.trans ?_⟩
  simp only [borderDetComplexity, iInf_subtype]

/-- Border determinantal complexity never exceeds exact determinantal complexity
(`\bdc(f) ≤ \dc(f)`, `main.tex:131`). -/
theorem borderDetComplexity_le_detComplexity (f : MvPolynomial σ K) :
    borderDetComplexity f ≤ detComplexity f := by
  exact Cslib.Circuits.Arithmetic.le_determinantalComplexity_iff.mpr fun _ hm ↦
    borderDetComplexity_le (HasDetRep.hasBorderDetRep hm)

/-- A polynomial `f : MvPolynomial σ K` has a border symmetric determinantal representation of size
`m` if there exists a sequence of polynomials `seq : ℕ → MvPolynomial σ K`, each admitting a
size-`m` symmetric determinantal representation, converging coefficientwise to `f`
(`main.tex:137-140`). -/
@[expose] def HasBorderSymmDetRep (f : MvPolynomial σ K) (m : ℕ) : Prop :=
  ∃ seq : ℕ → MvPolynomial σ K,
    (∀ j : ℕ, HasSymmDetRep (seq j) m) ∧
      ∀ α : σ →₀ ℕ, Filter.Tendsto (fun j ↦ (seq j).coeff α) Filter.atTop (nhds (f.coeff α))

/-- Every exact symmetric determinantal representation of size `m` is a border symmetric
determinantal representation of size `m`. -/
theorem HasSymmDetRep.hasBorderSymmDetRep {f : MvPolynomial σ K} {m : ℕ}
    (h : HasSymmDetRep f m) : HasBorderSymmDetRep f m := by
  exact ⟨fun _ ↦ f, fun _ ↦ h, fun _ ↦ tendsto_const_nhds⟩

/-- Every border symmetric determinantal representation of size `m` is an ordinary border
determinantal representation of size `m`. -/
theorem HasBorderSymmDetRep.hasBorderDetRep {f : MvPolynomial σ K} {m : ℕ}
    (h : HasBorderSymmDetRep f m) : HasBorderDetRep f m := by
  rcases h with ⟨seq, hsymm, htend⟩
  exact ⟨seq, fun j ↦ (hsymm j).hasDetRep, htend⟩

/-- The border symmetric determinantal complexity `\bsdc(f) : ℕ∞`, defined as the infimum of
`m : ℕ` over all border symmetric determinantal representations of `f` (`main.tex:137-140`). -/
noncomputable def borderSymmDetComplexity (f : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasBorderSymmDetRep f m), (m : ℕ∞)

/-- Any border symmetric determinantal representation of size `m` bounds
`borderSymmDetComplexity f ≤ m`. -/
theorem borderSymmDetComplexity_le {f : MvPolynomial σ K} {m : ℕ}
    (h : HasBorderSymmDetRep f m) : borderSymmDetComplexity f ≤ m := by
  unfold borderSymmDetComplexity
  exact iInf₂_le m h

/-- Characterization of `k ≤ borderSymmDetComplexity f`. -/
theorem le_borderSymmDetComplexity_iff {f : MvPolynomial σ K} {k : ℕ∞} :
    k ≤ borderSymmDetComplexity f ↔ ∀ m, HasBorderSymmDetRep f m → k ≤ m := by
  unfold borderSymmDetComplexity
  exact le_iInf₂_iff

/-- Whenever `borderSymmDetComplexity f ≠ ⊤`, it is attained by some finite `m : ℕ` with
`HasBorderSymmDetRep f m`. -/
theorem exists_hasBorderSymmDetRep_eq_of_ne_top {f : MvPolynomial σ K}
    (hne : borderSymmDetComplexity f ≠ ⊤) :
    ∃ m : ℕ, HasBorderSymmDetRep f m ∧ (m : ℕ∞) = borderSymmDetComplexity f := by
  have hex : ∃ m : ℕ, HasBorderSymmDetRep f m := by
    by_contra hno
    push Not at hno
    apply hne
    simp [borderSymmDetComplexity, hno]
  have : Nonempty {m : ℕ // HasBorderSymmDetRep f m} := nonempty_subtype.mpr hex
  obtain ⟨⟨m, hm⟩, hmin⟩ :=
    ENat.exists_eq_iInf fun m : {m : ℕ // HasBorderSymmDetRep f m} ↦ (m.1 : ℕ∞)
  refine ⟨m, hm, hmin.trans ?_⟩
  simp only [borderSymmDetComplexity, iInf_subtype]

/-- Border symmetric determinantal complexity never exceeds exact symmetric determinantal
complexity (`\bsdc(f) ≤ \sdc(f)`). -/
theorem borderSymmDetComplexity_le_symmDetComplexity (f : MvPolynomial σ K) :
    borderSymmDetComplexity f ≤ symmDetComplexity f := by
  exact le_symmDetComplexity_iff.mpr fun _ hm ↦ borderSymmDetComplexity_le hm.hasBorderSymmDetRep

/-- Ordinary border determinantal complexity never exceeds border symmetric determinantal
complexity (`\bdc(f) ≤ \bsdc(f)`). -/
theorem borderDetComplexity_le_borderSymmDetComplexity (f : MvPolynomial σ K) :
    borderDetComplexity f ≤ borderSymmDetComplexity f := by
  exact le_borderSymmDetComplexity_iff.mpr fun _ hm ↦ borderDetComplexity_le hm.hasBorderDetRep

/-- Over a Hausdorff (`T2Space`) topological commutative ring `K`, any polynomial `f` with a
size-`m` border determinantal representation has total degree at most `m` (`main.tex:761-764`). -/
theorem totalDegree_le_of_hasBorderDetRep [T2Space K] {f : MvPolynomial σ K} {m : ℕ}
    (h : HasBorderDetRep f m) : f.totalDegree ≤ m := by
  rcases h with ⟨seq, hrep, htend⟩
  rw [totalDegree, Finset.sup_le_iff]
  intro α hα
  by_contra hgt
  have hzero : ∀ j : ℕ, (seq j).coeff α = 0 := fun j ↦ by
    by_contra hne
    have hmem : α ∈ (seq j).support := mem_support_iff.mpr hne
    have hle : α.sum (fun _ k ↦ k) ≤ m :=
      (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k) hmem).trans
        (totalDegree_le_of_hasDetRep (hrep j))
    omega
  have ht0 : Filter.Tendsto (fun j ↦ (seq j).coeff α) Filter.atTop (nhds 0) := by
    simp [hzero]
  have hcoeff0 : f.coeff α = 0 := tendsto_nhds_unique (htend α) ht0
  exact (mem_support_iff.mp hα) hcoeff0

/-- Elementary total-degree lower bound on border determinantal complexity: over a Hausdorff
topological commutative ring, `(f.totalDegree : ℕ∞) ≤ borderDetComplexity f`. -/
theorem natCast_totalDegree_le_borderDetComplexity [T2Space K] (f : MvPolynomial σ K) :
    (f.totalDegree : ℕ∞) ≤ borderDetComplexity f := by
  exact le_borderDetComplexity_iff.mpr fun _ hm ↦
    Nat.cast_le.mpr (totalDegree_le_of_hasBorderDetRep hm)

end BorderComplexity

/-! ### 3. Diagonal and Fermat power sums -/

section PowerSums

/-- The diagonal power sum polynomial $F_{N,d} = \sum_{i=0}^{N-1} X_i^d$ (`main.tex:966`). -/
noncomputable def diagonalPowerSum (K : Type*) [CommSemiring K] (N d : ℕ) :
    MvPolynomial (Fin N) K :=
  ∑ i : Fin N, (X i : MvPolynomial (Fin N) K) ^ d

/-- Monomial-sum expansion of `diagonalPowerSum K N d`. -/
theorem diagonalPowerSum_eq_sum (K : Type*) [CommSemiring K] (N d : ℕ) :
    diagonalPowerSum K N d = ∑ i : Fin N, (X i : MvPolynomial (Fin N) K) ^ d := by
  unfold diagonalPowerSum
  rfl

@[simp]
theorem diagonalPowerSum_one (K : Type*) [CommSemiring K] (N : ℕ) :
    diagonalPowerSum K N 1 = ∑ i : Fin N, (X i : MvPolynomial (Fin N) K) := by
  simp [diagonalPowerSum]

/-- The Fermat power sum polynomial $F_n = \sum_{i=0}^{n-1} X_i^n$ (`main.tex:77`). -/
public noncomputable abbrev fermatPowerSum (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin n) K :=
  diagonalPowerSum K n n

@[simp]
theorem eval_diagonalPowerSum {K : Type*} [CommSemiring K] {N : ℕ} (d : ℕ) (x : Fin N → K) :
    eval x (diagonalPowerSum K N d) = ∑ i : Fin N, x i ^ d := by
  simp [diagonalPowerSum]

/-- `diagonalPowerSum K N d` is homogeneous of degree `d`. -/
theorem isHomogeneous_diagonalPowerSum (K : Type*) [CommSemiring K] (N d : ℕ) :
    (diagonalPowerSum K N d).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa only [one_mul] using (isHomogeneous_X K i).pow d

@[simp]
theorem pderiv_diagonalPowerSum {K : Type*} [CommSemiring K] {N : ℕ} (d : ℕ) (i : Fin N) :
    pderiv i (diagonalPowerSum K N d) = (d : MvPolynomial (Fin N) K) * X i ^ (d - 1) := by
  classical
  unfold diagonalPowerSum
  rw [map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem eval_pderiv_diagonalPowerSum {K : Type*} [CommSemiring K] {N : ℕ} (d : ℕ) (i : Fin N)
    (x : Fin N → K) :
    eval x (pderiv i (diagonalPowerSum K N d)) = (d : K) * x i ^ (d - 1) := by
  simp [pderiv_diagonalPowerSum]

/-- When `1 ≤ N` and `K` is nontrivial, `diagonalPowerSum K N d` has total degree `d`. -/
theorem totalDegree_diagonalPowerSum {K : Type*} [CommSemiring K] [Nontrivial K] {N : ℕ}
    (hN : 1 ≤ N) (d : ℕ) :
    (diagonalPowerSum K N d).totalDegree = d := by
  classical
  apply le_antisymm (isHomogeneous_diagonalPowerSum K N d).totalDegree_le
  by_cases hd0 : d = 0
  · subst hd0
    exact Nat.zero_le _
  · let i₀ : Fin N := ⟨0, hN⟩
    have hcoeff : (diagonalPowerSum K N d).coeff (Finsupp.single i₀ d) = 1 := by
      unfold diagonalPowerSum
      rw [coeff_sum, Finset.sum_eq_single i₀]
      · simp [X_pow_eq_monomial]
      · intro j _ hji₀
        have hne : Finsupp.single j d ≠ Finsupp.single i₀ d := by
          intro h
          have hj := DFunLike.congr_fun h j
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji₀] at hj
          exact hd0 hj
        simp [X_pow_eq_monomial, hne]
      · intro h
        exact (h (Finset.mem_univ i₀)).elim
    have hmem : Finsupp.single i₀ d ∈ (diagonalPowerSum K N d).support := by
      rw [mem_support_iff, hcoeff]
      exact one_ne_zero
    rw [totalDegree]
    have hle :=
      Finset.le_sup (f := fun s : Fin N →₀ ℕ ↦ s.sum fun _ k ↦ k) hmem
    simpa using hle

/-- Elementary degree lower bound `d ≤ \bdc(F_{N,d}) ≤ \dc(F_{N,d})` when `1 ≤ N`
(`main.tex:92-93`, `main.tex:761-764`). -/
theorem natCast_le_borderDetComplexity_diagonalPowerSum {K : Type*} [CommRing K] [Nontrivial K]
    [TopologicalSpace K] [T2Space K] {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    (d : ℕ∞) ≤ borderDetComplexity (diagonalPowerSum K N d) := by
  simpa [totalDegree_diagonalPowerSum hN d] using
    natCast_totalDegree_le_borderDetComplexity (diagonalPowerSum K N d)

end PowerSums

/-! ### 4. The derivative-slice polynomial system (Section 3, Equation (3)) -/

section SliceSystem

/-- The scaling constant $\alpha = 2^{-(n-1)} \in \mathbb{C}$ for the Fermat system
(`main.tex:325`). -/
noncomputable def fermatAlpha (n : ℕ) : ℂ :=
  ((2 : ℂ)⁻¹) ^ (n - 1)

/-- Power-of-two-inverse formula for `fermatAlpha n`. -/
theorem fermatAlpha_eq_inv_two_pow (n : ℕ) :
    fermatAlpha n = ((2 : ℂ)⁻¹) ^ (n - 1) := by
  unfold fermatAlpha
  rfl

@[simp]
theorem fermatAlpha_three : fermatAlpha 3 = 1 / 4 := by
  unfold fermatAlpha
  norm_num

/-- The `i`-th derivative-relation polynomial $P_i(f) = \partial_i f - \alpha \partial_{N-1} f$
(`0`-indexed: `i : Fin (N - 2)` relates coordinate `i` to coordinate `N - 2`, corresponding to
$1 \le i \le N - 2$ and $x_{N-1}$ in `1`-based indexing; `main.tex:329`). -/
noncomputable def derivDiffPoly {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (i : Fin (N - 2)) : MvPolynomial (Fin N) K :=
  pderiv ⟨i.1, by have := i.2; omega⟩ f - C α * pderiv ⟨N - 2, by have := i.2; omega⟩ f

@[simp]
theorem eval_derivDiffPoly {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (i : Fin (N - 2)) (x : Fin N → K) :
    eval x (derivDiffPoly f α i) =
      eval x (pderiv ⟨i.1, by have := i.2; omega⟩ f) -
        α * eval x (pderiv ⟨N - 2, by have := i.2; omega⟩ f) := by
  simp [derivDiffPoly]

@[simp]
theorem pderiv_derivDiffPoly {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (i : Fin (N - 2)) (c : Fin N) :
    pderiv c (derivDiffPoly f α i) =
      pderiv c (pderiv ⟨i.1, by have := i.2; omega⟩ f) -
        C α * pderiv c (pderiv ⟨N - 2, by have := i.2; omega⟩ f) := by
  simp [derivDiffPoly]

theorem derivDiffPoly_sum_C_mul {K ι : Type*} [CommRing K] {N : ℕ} (s : Finset ι)
    (c : ι → K) (g : ι → MvPolynomial (Fin N) K) (α : K) (i : Fin (N - 2)) :
    derivDiffPoly (∑ a ∈ s, C (c a) * g a) α i =
      ∑ a ∈ s, C (c a) * derivDiffPoly (g a) α i := by
  simp only [derivDiffPoly, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [pderiv_C_mul]
  ring

/-- The `N`-equation slice polynomial system
$\Phi_f = (f,\, X_{N-2} - 1,\, P_1(f), \dots, P_{N-2}(f))$ indexed by `Fin N`
(Equation (3), `main.tex:337` and `main.tex:724`). -/
noncomputable def sliceSystemPoly {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (r : Fin N) : MvPolynomial (Fin N) K :=
  if h0 : r.1 = 0 then f
  else if h1 : r.1 = 1 then X ⟨N - 2, by have := r.2; omega⟩ - 1
  else derivDiffPoly f α ⟨r.1 - 2, by have := r.2; omega⟩

@[simp]
theorem sliceSystemPoly_zero {K : Type*} [CommRing K] {N : ℕ} (hN : 1 ≤ N)
    (f : MvPolynomial (Fin N) K) (α : K) :
    sliceSystemPoly f α ⟨0, hN⟩ = f := by
  simp [sliceSystemPoly]

@[simp]
theorem sliceSystemPoly_one {K : Type*} [CommRing K] {N : ℕ} (hN : 2 ≤ N)
    (f : MvPolynomial (Fin N) K) (α : K) :
    sliceSystemPoly f α ⟨1, hN⟩ = X ⟨N - 2, by omega⟩ - 1 := by
  simp [sliceSystemPoly]

@[simp]
theorem sliceSystemPoly_add_two {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (i : Fin (N - 2)) :
    sliceSystemPoly f α ⟨i.1 + 2, by have := i.2; omega⟩ = derivDiffPoly f α i := by
  have h1 : i.1 + 2 ≠ 1 := by omega
  simp [sliceSystemPoly, h1]

theorem sliceSystemPoly_of_val_eq_zero {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) {r : Fin N} (hr : r.1 = 0) :
    sliceSystemPoly f α r = f := by
  simp [sliceSystemPoly, hr]

theorem sliceSystemPoly_of_val_eq_one {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) {r : Fin N} (hr : r.1 = 1) :
    sliceSystemPoly f α r = X ⟨N - 2, by have := r.2; omega⟩ - 1 := by
  simp [sliceSystemPoly, hr]

theorem sliceSystemPoly_of_two_le {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) {r : Fin N} (hr : 2 ≤ r.1) :
    sliceSystemPoly f α r = derivDiffPoly f α ⟨r.1 - 2, by have := r.2; omega⟩ := by
  have h0 : r.1 ≠ 0 := by omega
  have h1 : r.1 ≠ 1 := by omega
  simp [sliceSystemPoly, h0, h1]

/-- The evaluated slice map $\Phi_f(x) : \mathrm{Fin}\,N \to K$ (`main.tex:724`). -/
noncomputable def sliceSystemMap {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (x : Fin N → K) : Fin N → K :=
  fun r ↦ eval x (sliceSystemPoly f α r)

@[simp]
theorem sliceSystemMap_apply {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (x : Fin N → K) (r : Fin N) :
    sliceSystemMap f α x r = eval x (sliceSystemPoly f α r) := by
  unfold sliceSystemMap
  rfl

/-- Characterization of `sliceSystemMap f α x = 0` for `2 ≤ N`: $f(x) = 0$, $x_{N-2} = 1$, and
$P_i(f)(x) = 0$ for all `i : Fin (N - 2)` (Equation (3), `main.tex:337`). -/
theorem sliceSystemMap_eq_zero_iff {K : Type*} [CommRing K] {N : ℕ} (hN : 2 ≤ N)
    (f : MvPolynomial (Fin N) K) (α : K) (x : Fin N → K) :
    sliceSystemMap f α x = 0 ↔
      eval x f = 0 ∧
        x ⟨N - 2, by omega⟩ = 1 ∧
        ∀ i : Fin (N - 2), eval x (derivDiffPoly f α i) = 0 := by
  have hN1 : 1 ≤ N := by omega
  constructor
  · intro h
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · simpa [sliceSystemMap, sliceSystemPoly_zero hN1] using congrFun h ⟨0, hN1⟩
    · have h1 := congrFun h ⟨1, hN⟩
      simpa [sliceSystemMap, sliceSystemPoly_one hN, sub_eq_zero] using h1
    · have hi := congrFun h ⟨i.1 + 2, by have := i.2; omega⟩
      simpa [sliceSystemMap, sliceSystemPoly_add_two] using hi
  · rintro ⟨hf, hx1, hP⟩
    ext ⟨r, hr⟩
    by_cases hr0 : r = 0
    · subst hr0
      simpa [sliceSystemMap, sliceSystemPoly_zero hr] using hf
    · by_cases hr1 : r = 1
      · subst hr1
        simpa [sliceSystemMap, sliceSystemPoly_one hr, sub_eq_zero] using hx1
      · have hi : r - 2 < N - 2 := by omega
        rw [sliceSystemMap_apply, sliceSystemPoly_of_two_le f α (by dsimp; omega)]
        exact hP ⟨r - 2, hi⟩

/-- The `N × N` Jacobian matrix of `sliceSystemPoly f α` at `x : Fin N → K` (`main.tex:339-340`). -/
noncomputable def sliceJacobiMatrix {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (x : Fin N → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun r c ↦ eval x (pderiv c (sliceSystemPoly f α r))

@[simp]
theorem sliceJacobiMatrix_apply {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (x : Fin N → K) (r c : Fin N) :
    sliceJacobiMatrix f α x r c = eval x (pderiv c (sliceSystemPoly f α r)) := by
  unfold sliceJacobiMatrix
  rfl

/-- A point `x : Fin N → K` is a *simple* solution of the slice system (3) if $\Phi_f(x) = 0$ and
the Jacobian matrix `sliceJacobiMatrix f α x` has invertible determinant (`main.tex:339-341`). -/
@[expose] def IsSimpleSliceSolution {K : Type*} [CommRing K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (α : K) (x : Fin N → K) : Prop :=
  sliceSystemMap f α x = 0 ∧ IsUnit (sliceJacobiMatrix f α x).det

/-- A point `x : Fin N → K` is a *smooth zero* of `f` if $f(x) = 0$ and $\nabla f(x) \neq 0$
(`main.tex:201` and `main.tex:348`). -/
@[expose] def IsSmoothZero {K : Type*} [CommSemiring K] {N : ℕ}
    (f : MvPolynomial (Fin N) K) (x : Fin N → K) : Prop :=
  eval x f = 0 ∧ ∃ i : Fin N, eval x (pderiv i f) ≠ 0

/-- Every simple solution of `sliceSystemPoly f α` (when `1 ≤ N` over a nontrivial commutative
ring `K`) is a smooth zero of `f`, because row `0` of an invertible matrix cannot vanish
(`main.tex:753-756`). -/
theorem IsSimpleSliceSolution.isSmoothZero {K : Type*} [CommRing K] [Nontrivial K] {N : ℕ}
    (hN : 1 ≤ N) {f : MvPolynomial (Fin N) K} {α : K} {x : Fin N → K}
    (hx : IsSimpleSliceSolution f α x) : IsSmoothZero f x := by
  rcases hx with ⟨hmap, hunit⟩
  have hf0 : eval x f = 0 := by
    simpa [sliceSystemMap] using congrFun hmap ⟨0, hN⟩
  refine ⟨hf0, ?_⟩
  by_contra hgrad
  push Not at hgrad
  have hrow0 : sliceJacobiMatrix f α x ⟨0, hN⟩ = 0 := by
    ext c
    simpa [sliceJacobiMatrix] using hgrad c
  have hdet0 : (sliceJacobiMatrix f α x).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨0, hN⟩ fun c ↦ congrFun hrow0 c
  rw [hdet0] at hunit
  exact not_isUnit_zero hunit

end SliceSystem

end Papers.arxiv_2606_11090
