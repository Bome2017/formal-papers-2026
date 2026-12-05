module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Compositions of
   $n$-homomorphisms", arXiv:2604.13619 (v1), https://arxiv.org/abs/2604.13619. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.13619/README.md.
-/

public import Papers.arxiv_2604_13619.RecursionSymmetry
public import PaperLib.LinearAlgebra.Matrix.FundamentalTraceIdentity
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Matrix Trace, Pseudocharacter Bridges, and Structural Examples (`arXiv:2604.13619v1`)

Formalizes the matrix trace example, the representation-character construction, the
pseudocharacter correspondence via base change $B \otimes_{\mathbb{Z}} A$, and degree-sharpness
and non-closure examples from Darij Grinberg, *Compositions of $n$-homomorphisms*
(`arXiv:2604.13619v1`, dated 14 April 2026; `nfrobe.tex`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.13619».isCentral_matrixTrace`,
  `Papers.«arxiv-2604.13619».evalCycle_matrixTrace`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_matrixTrace`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_finMatrixTrace`: the matrix trace
  $\mathrm{Tr} : M_n(R) \to R$ is a Frobenius $|n|$-homomorphism.
- `Papers.«arxiv-2604.13619».not_isFrobeniusHom_pred_matrixTrace`,
  `Papers.«arxiv-2604.13619».not_isFrobeniusHom_pred_finMatrixTrace`,
  `Papers.«arxiv-2604.13619».not_exists_sum_nonUnitalRingHom_eq_matrixTrace`,
  `Papers.«arxiv-2604.13619».not_exists_sum_nonUnitalRingHom_eq_finMatrixTrace`: degree sharpness
  of the matrix trace and impossibility of writing $\mathrm{Tr}$ on $M_n(R)$ ($|n| \ge 2$,
  $R$ reduced and nontrivial) as a finite sum of non-unital ring homomorphisms.
- `Papers.«arxiv-2604.13619».IsFrobeniusHom.comp_nonUnitalRingHom`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_repTrace`: pullback of $n$-homomorphisms along
  non-unital ring homomorphisms and characters of matrix representations $\rho : A \to M_n(B)$.
- `Papers.«arxiv-2604.13619».IsAlgebraPseudocharacter`,
  `Papers.«arxiv-2604.13619».frobeniusMap_smul`,
  `Papers.«arxiv-2604.13619».tensorLift`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_tensorLift_iff`,
  `Papers.«arxiv-2604.13619».isAlgebraPseudocharacter_tensorLift_iff`: equivalence between
  $n$-homomorphisms $f : A \to^+ B$ and degree-$n$ $B$-algebra pseudocharacters
  $\widetilde{f} : B \otimes_{\mathbb{Z}} A \to_B B$.
- `Papers.«arxiv-2604.13619».frobeniusMap_const_one`,
  `Papers.«arxiv-2604.13619».frobeniusMap_mulLeft`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_nsmul_id`,
  `Papers.«arxiv-2604.13619».not_isFrobeniusHom_nsmul_id_pred`,
  `Papers.«arxiv-2604.13619».not_isFrobeniusHom_neg_id`,
  `Papers.«arxiv-2604.13619».not_isFrobeniusHom_neg_id_nat`: evaluation of $f_n$ at $(1, \dots, 1)$,
  scalar-multiple formula, sharpness of $n \cdot \mathrm{id}$, and failure of $-\mathrm{id}$ to be
  an $n$-homomorphism.

## Source correspondence

All references are to `nfrobe.tex`:
- Matrix trace `Example` (lines 303–311): `isFrobeniusHom_matrixTrace`,
  `isFrobeniusHom_finMatrixTrace`, `not_isFrobeniusHom_pred_matrixTrace`,
  `not_isFrobeniusHom_pred_finMatrixTrace`.
- Pseudocharacter discussion (lines 313–335): `IsAlgebraPseudocharacter`, `frobeniusMap_smul`,
  `tensorLift`, `isFrobeniusHom_tensorLift_iff`, `isAlgebraPseudocharacter_tensorLift_iff`.
- Representation characters and non-sum remark (`Remark`, lines 376–393):
  `isFrobeniusHom_repTrace`, `not_exists_sum_nonUnitalRingHom_eq_matrixTrace`,
  `not_exists_sum_nonUnitalRingHom_eq_finMatrixTrace`.
-/

public section

namespace Papers.arxiv_2604_13619

open scoped TensorProduct

section MatrixTrace

/-- The matrix trace additive homomorphism `Matrix.traceAddMonoidHom n R` is central. -/
theorem isCentral_matrixTrace (n R : Type*) [Fintype n] [CommRing R] :
    IsCentral (Matrix.traceAddMonoidHom n R) :=
  isCentral_iff.mpr fun A B ↦ Matrix.trace_mul_comm A B

/-- Cycle evaluation of `Matrix.traceAddMonoidHom n R` coincides with `Matrix.cycleTrace`. -/
theorem evalCycle_matrixTrace {I n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X : I → Matrix n n R) (c : Cycle I) :
    evalCycle (Matrix.traceAddMonoidHom n R) (isCentral_matrixTrace n R) X c =
      Matrix.cycleTrace X c := by
  induction c using Quot.inductionOn with | _ l
  simp only [Cycle.mk_eq_coe, evalCycle_coe, Matrix.cycleTrace_coe]
  rfl

/-- Explicit alternating cycle-trace expansion of `frobeniusMapOn` for the matrix trace. -/
theorem frobeniusMapOn_matrixTrace {I n R : Type*} [Fintype I] [DecidableEq I]
    [Fintype n] [DecidableEq n] [CommRing R] (X : I → Matrix n n R) :
    frobeniusMapOn (Matrix.traceAddMonoidHom n R) (isCentral_matrixTrace n R) X =
      ∑ σ : Equiv.Perm I,
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ c ∈ σ.allCycles, Matrix.cycleTrace X c := by
  rw [frobeniusMapOn_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [permCycleProd_def]
  congr 1
  exact Finset.prod_congr rfl fun c _ ↦ evalCycle_matrixTrace X c

/-- The matrix trace `Matrix.traceAddMonoidHom n R : Matrix n n R →+ R` is a Frobenius
`|n|`-homomorphism for every finite type `n` and commutative ring `R`. -/
theorem isFrobeniusHom_matrixTrace (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    IsFrobeniusHom (Matrix.traceAddMonoidHom n R) (Fintype.card n) := by
  refine isFrobeniusHom_of_isCentral (isCentral_matrixTrace n R) fun X ↦ ?_
  rw [frobeniusMap_eq_frobeniusMapOn, frobeniusMapOn_matrixTrace]
  exact Matrix.sum_sign_prod_allCycles_cycleTrace_eq_zero (by simp) X

/-- The trace of `n × n` matrices over any commutative ring `R` is a Frobenius `n`-homomorphism. -/
theorem isFrobeniusHom_finMatrixTrace (n : ℕ) (R : Type*) [CommRing R] :
    IsFrobeniusHom (Matrix.traceAddMonoidHom (Fin n) R) n := by
  simpa using isFrobeniusHom_matrixTrace (Fin n) R

/-- Degree sharpness of the matrix trace: for any nonempty finite type `n` and nontrivial
commutative ring `R`, `Matrix.traceAddMonoidHom n R` is not a Frobenius `(|n| - 1)`-homomorphism.
-/
theorem not_isFrobeniusHom_pred_matrixTrace (n R : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] [Nontrivial R] :
    ¬ IsFrobeniusHom (Matrix.traceAddMonoidHom n R) (Fintype.card n - 1) := by
  intro h
  have hcard : Fintype.card n - 1 + 1 = Fintype.card n :=
    Nat.sub_add_cancel Fintype.card_pos
  let e : Fin (Fintype.card n - 1 + 1) ≃ n := (Fin.castOrderIso hcard).toEquiv.trans
    (Fintype.equivFin n).symm
  let X : n → Matrix n n R := fun i ↦ Matrix.single i i (1 : R)
  have hzero := h.frobeniusMap_succ_eq_zero (X ∘ e)
  have heq : frobeniusMap (Matrix.traceAddMonoidHom n R) h.isCentral (Fintype.card n - 1 + 1)
      (X ∘ e) = 1 := by
    rw [frobeniusMap_fin_equiv (Matrix.traceAddMonoidHom n R) h.isCentral e X,
      frobeniusMapOn_matrixTrace]
    exact Matrix.sum_sign_prod_allCycles_cycleTrace_single_diag n R
  exact one_ne_zero (heq.symm.trans hzero)

/-- Degree sharpness on `Fin (n + 1)`: over any nontrivial commutative ring `R`, the matrix trace
on `Matrix (Fin (n + 1)) (Fin (n + 1)) R` is not a Frobenius `n`-homomorphism. -/
theorem not_isFrobeniusHom_pred_finMatrixTrace (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsFrobeniusHom (Matrix.traceAddMonoidHom (Fin (n + 1)) R) n := by
  simpa using not_isFrobeniusHom_pred_matrixTrace (Fin (n + 1)) R

/-- Over a nontrivial reduced commutative ring `R` and a nontrivial finite index type `n`, the
matrix trace cannot be written as a finite sum of non-unital ring homomorphisms
`Matrix n n R →ₙ+* R`. -/
theorem not_exists_sum_nonUnitalRingHom_eq_matrixTrace (n R : Type*)
    [Fintype n] [Nontrivial n] [CommRing R] [IsReduced R] [Nontrivial R] :
    ¬ ∃ (k : ℕ) (φ : Fin k → Matrix n n R →ₙ+* R),
        Matrix.traceAddMonoidHom n R = ∑ i, (φ i).toAddMonoidHom := by
  classical
  rintro ⟨k, φ, hφ⟩
  obtain ⟨i₀, _⟩ := exists_pair_ne n
  have hzero : ∀ i : Fin k, φ i = 0 := fun i ↦ Matrix.nonUnitalRingHom_eq_zero (φ i)
  have hsum : (∑ i : Fin k, (φ i).toAddMonoidHom) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hzero i]; rfl
  rw [hsum] at hφ
  have heval := congrArg (fun g : Matrix n n R →+ R ↦ g (Matrix.single i₀ i₀ (1 : R))) hφ
  simp only [Matrix.traceAddMonoidHom_apply, Matrix.trace_single_eq_same,
    AddMonoidHom.zero_apply] at heval
  exact one_ne_zero heval

/-- Specialization of `not_exists_sum_nonUnitalRingHom_eq_matrixTrace` to `Fin (n + 2)` matrices
over a nontrivial reduced commutative ring `R`. -/
theorem not_exists_sum_nonUnitalRingHom_eq_finMatrixTrace (n : ℕ) (R : Type*)
    [CommRing R] [IsReduced R] [Nontrivial R] :
    ¬ ∃ (k : ℕ) (φ : Fin k → Matrix (Fin (n + 2)) (Fin (n + 2)) R →ₙ+* R),
        Matrix.traceAddMonoidHom (Fin (n + 2)) R = ∑ i, (φ i).toAddMonoidHom :=
  not_exists_sum_nonUnitalRingHom_eq_matrixTrace (Fin (n + 2)) R

/-- Pulling back a central map `f : A' →+ B` along a non-unital ring homomorphism `ρ : A →ₙ+* A'`
commutes with the $m$-Frobenius map. -/
theorem frobeniusMap_comp_nonUnitalRingHom {A A' B : Type*} [Ring A] [Ring A'] [CommRing B]
    (f : A' →+ B) (hf : IsCentral f) (ρ : A →ₙ+* A') (m : ℕ) (a : Fin m → A) :
    frobeniusMap (f.comp ρ.toAddMonoidHom) (hf.comp_nonUnitalRingHom ρ) m a =
      frobeniusMap f hf m (ρ ∘ a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [frobeniusMap_succ (f.comp ρ.toAddMonoidHom) (hf.comp_nonUnitalRingHom ρ) m a,
      frobeniusMap_succ f hf m (ρ ∘ a), AddMonoidHom.comp_apply,
      NonUnitalRingHom.coe_toAddMonoidHom, Function.comp_apply, ih (a ∘ Fin.castSucc)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih]
    refine frobeniusMap_congr f hf fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp [map_mul]
    · simp [hj]

/-- Right-composing a Frobenius $n$-homomorphism with a non-unital ring homomorphism yields a
Frobenius $n$-homomorphism. -/
theorem IsFrobeniusHom.comp_nonUnitalRingHom {A A' B : Type*} [Ring A] [Ring A'] [CommRing B]
    {f : A' →+ B} {n : ℕ} (hf : IsFrobeniusHom f n) (ρ : A →ₙ+* A') :
    IsFrobeniusHom (f.comp ρ.toAddMonoidHom) n := by
  refine isFrobeniusHom_of_isCentral (hf.isCentral.comp_nonUnitalRingHom ρ) fun a ↦ ?_
  rw [frobeniusMap_comp_nonUnitalRingHom f hf.isCentral ρ (n + 1) a]
  exact hf.frobeniusMap_succ_eq_zero (ρ ∘ a)

/-- The character `Tr ∘ ρ` of any matrix representation `ρ : A →+* Matrix n n B` is a Frobenius
`|n|`-homomorphism. -/
theorem isFrobeniusHom_repTrace {A B : Type*} (n : Type*) [Ring A] [CommRing B]
    [Fintype n] [DecidableEq n] (ρ : A →+* Matrix n n B) :
    IsFrobeniusHom ((Matrix.traceAddMonoidHom n B).comp ρ.toAddMonoidHom) (Fintype.card n) :=
  (isFrobeniusHom_matrixTrace n B).comp_nonUnitalRingHom ρ.toNonUnitalRingHom

end MatrixTrace

section PseudocharacterBridge

/-- A $B$-linear map `φ : A →ₗ[B] B` from a $B$-algebra `A` to its commutative base ring `B` is an
*algebra pseudocharacter* of degree `n` if its underlying $\mathbb{Z}$-linear map is a Frobenius
$n$-homomorphism. -/
def IsAlgebraPseudocharacter {A B : Type*} [CommRing B] [Ring A] [Algebra B A]
    (φ : A →ₗ[B] B) (n : ℕ) : Prop :=
  IsFrobeniusHom φ.toAddMonoidHom n

/-- Definitional unfolding of `IsAlgebraPseudocharacter`. -/
theorem isAlgebraPseudocharacter_def {A B : Type*} [CommRing B] [Ring A] [Algebra B A]
    (φ : A →ₗ[B] B) (n : ℕ) :
    IsAlgebraPseudocharacter φ n = IsFrobeniusHom φ.toAddMonoidHom n := by
  rfl

/-- A $B$-linear map `φ : A →ₗ[B] B` is a degree-`n` algebra pseudocharacter if and only if its
underlying $\mathbb{Z}$-linear map is a Frobenius `n`-homomorphism. -/
@[simp]
theorem isAlgebraPseudocharacter_iff_isFrobeniusHom {A B : Type*} [CommRing B] [Ring A]
    [Algebra B A] (φ : A →ₗ[B] B) (n : ℕ) :
    IsAlgebraPseudocharacter φ n ↔ IsFrobeniusHom φ.toAddMonoidHom n := by
  rfl

private lemma evalCycle_update_smul {A B α : Type*} [CommRing B] [Ring A] [Algebra B A]
    [DecidableEq α] (φ : A →ₗ[B] B) (hf : IsCentral φ.toAddMonoidHom)
    (a : α → A) {i : α} (b : B) (x : A) {c : Cycle α} (hc : c.Nodup) (hi : i ∈ c) :
    evalCycle φ.toAddMonoidHom hf (Function.update a i (b • x)) c =
      b * evalCycle φ.toAddMonoidHom hf (Function.update a i x) c := by
  obtain ⟨r, rfl, hir⟩ := Cycle.exists_cons_eq_of_mem_nodup hc hi
  have hr : ∀ z : A, r.map (Function.update a i z) = r.map a := fun z ↦
    List.map_congr_left fun w hw ↦
      Function.update_of_ne (fun h ↦ hir (by subst h; exact hw)) z a
  simp only [evalCycle_coe, List.map_cons, Function.update_self, List.prod_cons, hr,
    smul_mul_assoc, LinearMap.toAddMonoidHom_coe, map_smul, smul_eq_mul]

private lemma permCycleProd_update_smul {A B α : Type*} [CommRing B] [Ring A] [Algebra B A]
    [Fintype α] [DecidableEq α] (φ : A →ₗ[B] B) (hf : IsCentral φ.toAddMonoidHom)
    (a : α → A) (i : α) (b : B) (x : A) (σ : Equiv.Perm α) :
    permCycleProd φ.toAddMonoidHom hf (Function.update a i (b • x)) σ =
      b * permCycleProd φ.toAddMonoidHom hf (Function.update a i x) σ := by
  simp only [permCycleProd_def]
  set c₀ := σ.fullCycleOf i
  have hc₀ : c₀ ∈ σ.allCycles := σ.fullCycleOf_mem_allCycles i
  have hi₀ : i ∈ c₀ := Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl
  have huniq : ∀ c ∈ σ.allCycles.erase c₀, i ∉ c := fun c hc hic ↦
    (Finset.mem_erase.mp hc).1 ((σ.existsUnique_mem_allCycles i).unique
      ⟨(Finset.mem_erase.mp hc).2, hic⟩ ⟨hc₀, hi₀⟩)
  have hprod : ∀ z : A,
      ∏ c ∈ σ.allCycles, evalCycle φ.toAddMonoidHom hf (Function.update a i z) c =
        evalCycle φ.toAddMonoidHom hf (Function.update a i z) c₀ *
          ∏ c ∈ σ.allCycles.erase c₀, evalCycle φ.toAddMonoidHom hf a c := fun z ↦ by
    rw [← Finset.mul_prod_erase _ _ hc₀]
    congr 1
    exact Finset.prod_congr rfl fun c hc ↦
      evalCycle_update_of_notMem φ.toAddMonoidHom hf a z (huniq c hc)
  rw [hprod (b • x), hprod x,
    evalCycle_update_smul φ hf a b x (σ.nodup_fullCycleOf i) hi₀, mul_assoc]

/-- For a $B$-linear map `φ : A →ₗ[B] B` on a $B$-algebra `A`, its $n$-Frobenius map is
$B$-linear in each coordinate. -/
theorem frobeniusMap_smul {A B : Type*} [CommRing B] [Ring A] [Algebra B A]
    (φ : A →ₗ[B] B) (hf : IsCentral φ.toAddMonoidHom) {n : ℕ} (a : Fin n → A)
    (i : Fin n) (b : B) (x : A) :
    frobeniusMap φ.toAddMonoidHom hf n (Function.update a i (b • x)) =
      b * frobeniusMap φ.toAddMonoidHom hf n (Function.update a i x) := by
  rw [frobeniusMap_eq_frobeniusMapOn, frobeniusMap_eq_frobeniusMapOn,
    frobeniusMapOn_def, frobeniusMapOn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [permCycleProd_update_smul φ hf a i b x σ]
  ring

/-- Scaling every coordinate of a tuple `a : Fin n → A` by `b : Fin n → B` scales the $n$-Frobenius
map of a $B$-linear central map `φ : A →ₗ[B] B` by `∏ i, b i`. -/
theorem frobeniusMap_smul_pi {A B : Type*} [CommRing B] [Ring A] [Algebra B A]
    (φ : A →ₗ[B] B) (hf : IsCentral φ.toAddMonoidHom) {n : ℕ}
    (b : Fin n → B) (a : Fin n → A) :
    frobeniusMap φ.toAddMonoidHom hf n (fun i ↦ b i • a i) =
      (∏ i : Fin n, b i) * frobeniusMap φ.toAddMonoidHom hf n a := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      frobeniusMap φ.toAddMonoidHom hf n
          (fun i : Fin n ↦ if i.1 < k then b i • a i else a i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), b i) *
          frobeniusMap φ.toAddMonoidHom hf n a := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      let i₀ : Fin n := ⟨k, hk⟩
      let u : Fin n → A := fun i ↦ if i.1 < k then b i • a i else a i
      have hupd_lhs : (fun i : Fin n ↦ if i.1 < k + 1 then b i • a i else a i) =
          Function.update u i₀ (b i₀ • a i₀) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [i₀]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [u, hi, hlt]
      have hupd_rhs : u = Function.update u i₀ (a i₀) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [u, i₀]
        · simp [hi]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases hik : i.1 = k
          · exact Or.inl (Fin.ext hik)
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · simp [i₀]
          · omega
      have hi₀_not : i₀ ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by
        simp [i₀]
      rw [hupd_lhs, frobeniusMap_smul φ hf u i₀ (b i₀) (a i₀), ← hupd_rhs,
        ih (Nat.le_of_succ_le hk), hfilt, Finset.prod_insert hi₀_not, mul_assoc]
  simpa using hstep n le_rfl

private def tensorLiftZ {A B : Type*} [Ring A] [CommRing B] (f : A →+ B) :
    (B ⊗[ℤ] A) →ₗ[ℤ] B :=
  TensorProduct.lift
    { toFun := fun b ↦
        { toFun := fun a ↦ b * f a
          map_add' := fun a₁ a₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun k a ↦ by
            rw [map_zsmul f k a]
            simp only [RingHom.id_apply, zsmul_eq_mul]
            ring }
      map_add' := fun b₁ b₂ ↦ by
        ext a
        simp [add_mul]
      map_smul' := fun k b ↦ by
        ext a
        simp [zsmul_eq_mul, mul_assoc] }

/-- Canonical $B$-linear extension $\widetilde{f} : B \otimes_{\mathbb{Z}} A \to_B B$ of a
$\mathbb{Z}$-linear map `f : A →+ B`, characterized by `b ⊗ₜ[ℤ] a ↦ b * f a`. -/
def tensorLift {A B : Type*} [Ring A] [CommRing B] (f : A →+ B) :
    (B ⊗[ℤ] A) →ₗ[B] B where
  toFun x := tensorLiftZ f x
  map_add' x y := (tensorLiftZ f).map_add x y
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul b a =>
      change (c * b) * f a = c * (b * f a)
      exact mul_assoc c b (f a)
    | add x y ihx ihy =>
      simp only [smul_add, map_add, RingHom.id_apply, smul_eq_mul] at ihx ihy ⊢
      rw [ihx, ihy, mul_add]

/-- Evaluation of `tensorLift f` on a pure tensor `b ⊗ₜ[ℤ] a`. -/
@[simp]
theorem tensorLift_tmul {A B : Type*} [Ring A] [CommRing B] (f : A →+ B) (b : B) (a : A) :
    tensorLift f (b ⊗ₜ[ℤ] a) = b * f a := by
  rfl

/-- Uniqueness of `tensorLift f`: any $B$-linear map `(B ⊗[ℤ] A) →ₗ[B] B` agreeing with
`b ⊗ₜ[ℤ] a ↦ b * f a` on pure tensors equals `tensorLift f`. -/
theorem tensorLift_unique {A B : Type*} [Ring A] [CommRing B] (f : A →+ B)
    (g : (B ⊗[ℤ] A) →ₗ[B] B) (hg : ∀ b a, g (b ⊗ₜ[ℤ] a) = b * f a) :
    g = tensorLift f := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b a => exact hg b a
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- `tensorLift f` is central on $B \otimes_{\mathbb{Z}} A$ if and only if `f` is central on `A`.
-/
theorem isCentral_tensorLift_iff {A B : Type*} [Ring A] [CommRing B] (f : A →+ B) :
    IsCentral (tensorLift f).toAddMonoidHom ↔ IsCentral f := by
  constructor
  · intro h
    refine isCentral_iff.mpr fun a₁ a₂ ↦ ?_
    have hmul := h.mul_comm ((1 : B) ⊗ₜ[ℤ] a₁) ((1 : B) ⊗ₜ[ℤ] a₂)
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using hmul
  · intro hf
    refine isCentral_iff.mpr fun x y ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul b₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₂ a₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        simp only [LinearMap.toAddMonoidHom_coe, tensorLift_tmul, mul_comm b₁ b₂,
          hf.mul_comm a₁ a₂]
      | add y₁ y₂ ih₁ ih₂ =>
        simp only [mul_add, add_mul, map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [add_mul, mul_add, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]

/-- Evaluating the $m$-Frobenius map of `tensorLift f` on a tuple of pure tensors
`fun i ↦ b i ⊗ₜ[ℤ] a i` factors out `∏ i, b i` times `frobeniusMap f hf m a`. -/
theorem frobeniusMap_tensorLift_tmul {A B : Type*} [Ring A] [CommRing B]
    (f : A →+ B) (hf : IsCentral f) (m : ℕ) (b : Fin m → B) (a : Fin m → A) :
    frobeniusMap (tensorLift f).toAddMonoidHom ((isCentral_tensorLift_iff f).mpr hf) m
        (fun i ↦ b i ⊗ₜ[ℤ] a i) =
      (∏ i : Fin m, b i) * frobeniusMap f hf m a := by
  have htf : IsCentral (tensorLift f).toAddMonoidHom := (isCentral_tensorLift_iff f).mpr hf
  have hsmul : (fun i : Fin m ↦ b i ⊗ₜ[ℤ] a i) =
      fun i : Fin m ↦ b i • ((1 : B) ⊗ₜ[ℤ] a i) := by
    ext i
    change b i ⊗ₜ[ℤ] a i = (b i * 1) ⊗ₜ[ℤ] a i
    rw [mul_one]
  rw [hsmul, frobeniusMap_smul_pi (tensorLift f) htf b (fun i ↦ (1 : B) ⊗ₜ[ℤ] a i)]
  congr 1
  let ι : A →ₙ+* (B ⊗[ℤ] A) :=
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := B) (B := A)).toRingHom.toNonUnitalRingHom
  have hcomp : (tensorLift f).toAddMonoidHom.comp ι.toAddMonoidHom = f := by
    ext a
    change tensorLift f ((1 : B) ⊗ₜ[ℤ] a) = f a
    simp
  have hpull := frobeniusMap_comp_nonUnitalRingHom (tensorLift f).toAddMonoidHom htf ι m a
  have hlhs : frobeniusMap ((tensorLift f).toAddMonoidHom.comp ι.toAddMonoidHom)
      (htf.comp_nonUnitalRingHom ι) m a = frobeniusMap f hf m a := by
    congr 1
  exact hpull.symm.trans hlhs

private lemma frobeniusMap_tensorLift_eq_zero_of_tmul {A B : Type*} [Ring A] [CommRing B]
    (f : A →+ B) (htf : IsCentral (tensorLift f).toAddMonoidHom) {m : ℕ}
    (htmul : ∀ (b : Fin m → B) (a : Fin m → A),
      frobeniusMap (tensorLift f).toAddMonoidHom htf m (fun i ↦ b i ⊗ₜ[ℤ] a i) = 0)
    (t : Fin m → B ⊗[ℤ] A) :
    frobeniusMap (tensorLift f).toAddMonoidHom htf m t = 0 := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m) (u : Fin m → B ⊗[ℤ] A),
      (∀ i : Fin m, k ≤ i.1 → ∃ (b : B) (a : A), u i = b ⊗ₜ[ℤ] a) →
      frobeniusMap (tensorLift f).toAddMonoidHom htf m u = 0 := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      have hall : ∀ i : Fin m, ∃ (b : B) (a : A), u i = b ⊗ₜ[ℤ] a :=
        fun i ↦ hu i (Nat.zero_le i.1)
      choose b a hba using hall
      rw [frobeniusMap_congr (tensorLift f).toAddMonoidHom htf hba]
      exact htmul b a
    | succ k ih =>
      intro u hu
      let i₀ : Fin m := ⟨k, hk⟩
      have hupd : u = Function.update u i₀ (u i₀) := (Function.update_eq_self i₀ u).symm
      rw [hupd]
      generalize u i₀ = x
      induction x using TensorProduct.inductionOn with
      | tmul b a =>
        refine ih (Nat.le_of_succ_le hk) (Function.update u i₀ (b ⊗ₜ[ℤ] a)) fun i hi ↦ ?_
        by_cases hii₀ : i = i₀
        · subst hii₀
          exact ⟨b, a, by simp⟩
        · have hlt : k + 1 ≤ i.1 := by
            have hne : i.1 ≠ k := fun h ↦ hii₀ (Fin.ext h)
            omega
          obtain ⟨bi, ai, hai⟩ := hu i hlt
          exact ⟨bi, ai, by simp [hii₀, hai]⟩
      | add x y ihx ihy =>
        rw [frobeniusMap_update_add (tensorLift f).toAddMonoidHom htf u i₀ x y, ihx, ihy, add_zero]
  exact hstep m le_rfl t fun i hi ↦ absurd hi (not_le_of_gt i.2)

/-- A $\mathbb{Z}$-linear map `f : A →+ B` is a Frobenius $n$-homomorphism if and only if its
$B$-linear extension `tensorLift f : B ⊗[ℤ] A →ₗ[B] B` is a Frobenius $n$-homomorphism. -/
theorem isFrobeniusHom_tensorLift_iff {A B : Type*} [Ring A] [CommRing B]
    (f : A →+ B) (n : ℕ) :
    IsFrobeniusHom (tensorLift f).toAddMonoidHom n ↔ IsFrobeniusHom f n := by
  constructor
  · intro h
    have hf : IsCentral f := (isCentral_tensorLift_iff f).mp h.isCentral
    refine isFrobeniusHom_of_isCentral hf fun a ↦ ?_
    have h1 := h.frobeniusMap_succ_eq_zero (fun i ↦ (1 : B) ⊗ₜ[ℤ] a i)
    have heval := frobeniusMap_tensorLift_tmul f hf (n + 1) (fun _ ↦ (1 : B)) a
    simp only [Finset.prod_const_one, one_mul] at heval
    exact heval.symm.trans h1
  · intro h
    have htf : IsCentral (tensorLift f).toAddMonoidHom :=
      (isCentral_tensorLift_iff f).mpr h.isCentral
    refine isFrobeniusHom_of_isCentral htf fun t ↦ ?_
    refine frobeniusMap_tensorLift_eq_zero_of_tmul f htf (fun b a ↦ ?_) t
    rw [frobeniusMap_tensorLift_tmul f h.isCentral (n + 1) b a,
      h.frobeniusMap_succ_eq_zero a, mul_zero]

/-- A $\mathbb{Z}$-linear map `f : A →+ B` is a Frobenius $n$-homomorphism if and only if its
$B$-linear extension `tensorLift f : B ⊗[ℤ] A →ₗ[B] B` is a degree-$n$ algebra pseudocharacter. -/
theorem isAlgebraPseudocharacter_tensorLift_iff {A B : Type*} [Ring A] [CommRing B]
    (f : A →+ B) (n : ℕ) :
    IsAlgebraPseudocharacter (tensorLift f) n ↔ IsFrobeniusHom f n := by
  rw [isAlgebraPseudocharacter_iff_isFrobeniusHom, isFrobeniusHom_tensorLift_iff]

end PseudocharacterBridge

section UnitsAndSharpness

/-- Evaluating the $n$-Frobenius map of a central map `f : A →+ B` on the constant tuple
`(1, …, 1)` yields the falling factorial $\prod_{j = 0}^{n - 1} (f(1) - j)$. -/
theorem frobeniusMap_const_one {A B : Type*} [Ring A] [CommRing B]
    (f : A →+ B) (hf : IsCentral f) (n : ℕ) :
    frobeniusMap f hf n (fun _ ↦ (1 : A)) = ∏ j ∈ Finset.range n, (f 1 - (j : B)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [frobeniusMap_succ f hf n (fun _ ↦ (1 : A)), Finset.prod_range_succ, ← ih]
    have hupd : ∀ i : Fin n,
        Function.update ((fun _ : Fin (n + 1) ↦ (1 : A)) ∘ Fin.castSucc) i 1 =
          fun _ ↦ (1 : A) := fun i ↦ by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    have hsum :
        (∑ i : Fin n, frobeniusMap f hf n
          (Function.update ((fun _ : Fin (n + 1) ↦ (1 : A)) ∘ Fin.castSucc) i (1 * 1))) =
          (n : B) * frobeniusMap f hf n (fun _ ↦ (1 : A)) := by
      simp only [mul_one, hupd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    change f 1 * frobeniusMap f hf n (fun _ ↦ 1) -
        (n : B) * frobeniusMap f hf n (fun _ ↦ 1) =
      frobeniusMap f hf n (fun _ ↦ 1) * (f 1 - (n : B))
    ring

/-- For left multiplication `AddMonoidHom.mulLeft c : B →+ B` on a commutative ring `B`, the
$m$-Frobenius map evaluates to $\bigl(\prod_{j=0}^{m-1} (c - j)\bigr) \prod_{i} a_i$. -/
theorem frobeniusMap_mulLeft {B : Type*} [CommRing B] (c : B) (m : ℕ) (a : Fin m → B) :
    frobeniusMap (AddMonoidHom.mulLeft c) (IsCentral.of_commRing _) m a =
      (∏ j ∈ Finset.range m, (c - (j : B))) * ∏ i : Fin m, a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [frobeniusMap_succ (AddMonoidHom.mulLeft c) (IsCentral.of_commRing _) m a,
      ih (a ∘ Fin.castSucc), Finset.prod_range_succ, Fin.prod_univ_castSucc]
    have hterm : ∀ i : Fin m,
        frobeniusMap (AddMonoidHom.mulLeft c) (IsCentral.of_commRing _) m
          (Function.update (a ∘ Fin.castSucc) i (a (Fin.castSucc i) * a (Fin.last m))) =
          (∏ j ∈ Finset.range m, (c - (j : B))) *
            ((∏ k : Fin m, a k.castSucc) * a (Fin.last m)) := fun i ↦ by
      rw [ih]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k : Fin m ↦ a k.castSucc) (Finset.mem_univ i)]
      have herase :
          ∏ k ∈ Finset.univ.erase i,
              Function.update (a ∘ Fin.castSucc) i (a i.castSucc * a (Fin.last m)) k =
            ∏ k ∈ Finset.univ.erase i, a k.castSucc :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [Function.update_self, herase]
      ring
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      AddMonoidHom.coe_mulLeft, Function.comp_apply]
    ring

/-- On any commutative ring `B`, the `n`-fold multiple `n • AddMonoidHom.id B` of the identity map
is a Frobenius `n`-homomorphism. -/
theorem isFrobeniusHom_nsmul_id (B : Type*) [CommRing B] (n : ℕ) :
    IsFrobeniusHom (n • AddMonoidHom.id B) n := by
  have heq : n • AddMonoidHom.id B = AddMonoidHom.mulLeft (n : B) := by
    ext x
    simp
  rw [heq]
  refine isFrobeniusHom_of_isCentral (IsCentral.of_commRing _) fun a ↦ ?_
  rw [frobeniusMap_mulLeft]
  have hprod : (∏ j ∈ Finset.range (n + 1), ((n : B) - (j : B))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n)) (sub_self _)
  rw [hprod, zero_mul]

/-- Degree sharpness of `n • AddMonoidHom.id ℤ`: the map `(n + 1) • AddMonoidHom.id ℤ` is not a
Frobenius `n`-homomorphism. -/
theorem not_isFrobeniusHom_nsmul_id_pred (n : ℕ) :
    ¬ IsFrobeniusHom ((n + 1) • AddMonoidHom.id ℤ) n := by
  intro h
  have hzero := h.frobeniusMap_succ_eq_zero (fun _ ↦ (1 : ℤ))
  rw [frobeniusMap_const_one] at hzero
  obtain ⟨j, hj, hfac⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hjlt : j < n + 1 := Finset.mem_range.mp hj
  simp only [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, nsmul_eq_mul, mul_one] at hfac
  omega

/-- The negation `-AddMonoidHom.id ℤ` of the identity ring homomorphism on `ℤ` is not a Frobenius
`1`-homomorphism. -/
theorem not_isFrobeniusHom_neg_id :
    ¬ IsFrobeniusHom (-AddMonoidHom.id ℤ) 1 := by
  intro h
  have hmul := (isFrobeniusHom_one_iff (-AddMonoidHom.id ℤ)).mp h 1 1
  simp at hmul

/-- More generally, `-AddMonoidHom.id ℤ` is not a Frobenius `n`-homomorphism for any `n : ℕ`. -/
theorem not_isFrobeniusHom_neg_id_nat (n : ℕ) :
    ¬ IsFrobeniusHom (-AddMonoidHom.id ℤ) n := by
  intro h
  have hzero := h.frobeniusMap_succ_eq_zero (fun _ ↦ (1 : ℤ))
  rw [frobeniusMap_const_one] at hzero
  obtain ⟨j, _, hfac⟩ := Finset.prod_eq_zero_iff.mp hzero
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at hfac
  omega

end UnitsAndSharpness

end Papers.arxiv_2604_13619
