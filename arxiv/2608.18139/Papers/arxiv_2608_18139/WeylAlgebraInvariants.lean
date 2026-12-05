module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.WeylDiscriminant
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Invariant Differential Operators and the Localized Weyl Subalgebra $\mathcal{W}_n$

Formalizes the inclusion chain and strictness analysis for $\mathcal{W}_n$ from Section 6.1 of
`arXiv:2608.18139` under standard Lean axioms: $G(r, n)$-actions, invariant Weyl subalgebras,
Grothendieck-to-Weyl equivalence, double inclusion chain, and sharp strictness boundary.

## Main declarations

- `grnPolyAlgEquiv`, `grnWeylAlgEquiv`, `grnInvariantWeylSubalgebra`: left $G(r, n)$-actions on
  $\mathbb{C}[x]$ and $W_n$, and the invariant Weyl subalgebra $W_n^{G(r, n)}$.
- `grnLocAwayAlgEquiv`, `grnLocWeylAlgEquiv`, `grnInvariantLocWeylSubalgebra`: induced
  $G(r, n)$-actions on the localized polynomial and Weyl algebras and invariant subalgebra
  $((W_n)_{\mathrm{disc}_{G(r, n)}})^{G(r, n)}$.
- `mem_weylAlgebra_of_mem_differentialOperators`: equality of Grothendieck finite-order
  differential operators on $\mathbb{C}[x]$ with `weylAlgebra ℂ (Fin n)`.
- `map_grnInvariantWeylSubalgebra_le_weylSubalgebraGrn`,
  `weylSubalgebraGrn_le_grnInvariantLocWeylSubalgebra`, `remark_14_weyl_inclusions`: double
  inclusion chain $W_n^{G(r, n)} \subseteq \mathcal{W}_n \subseteq
  ((W_n)_{\mathrm{disc}_{G(r, n)}})^{G(r, n)}$.
- `grnSymmDiffOpLoc_last_notMem_range_weylToGrnDiscLoc`,
  `exists_grnSymmDiffOpLoc_notMem_range_weylToGrnDiscLoc`, `remark_14_strict_inclusion`,
  `remark_14_eq_of_one_one`, `remark_14_strict_inclusion_iff`: sharp strictness criterion
  $1 \le n \land (2 \le r \lor 2 \le n)$ and $(n, r) = (1, 1)$ collapse.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 6.1):
  - Remark on $\mathcal{W}_n$ not being the full ring of invariant differential operators:
    `remark_14_weyl_inclusions`, `remark_14_strict_inclusion`, `remark_14_eq_of_one_one`,
    `remark_14_strict_inclusion_iff`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2608_18139
open MvPolynomial (X C eval aeval pderiv weylAlgebra weylPderiv)
open TauCeti
private abbrev polyRing (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev locAlg (n r : ℕ) := Localization.Away (discGrn n r ℂ)
private noncomputable abbrev polyDiffOp (n m : ℕ) :=
  differentialOperators ℂ (polyRing n) (polyRing n) (polyRing n) m
private noncomputable abbrev polyEnd (n : ℕ) := WeylAlgebra.toPolynomialEndAlgHom ℂ (Fin n)
private noncomputable abbrev wx (n : ℕ) := WeylAlgebra.ofMvPolynomialX ℂ (Fin n)
private lemma mul_oreDiv_eq {n r : ℕ} [NeZero r] (w : _) (s : discPowSubmonoid n r) :
    weylToGrnDiscLoc n r s.1 * (w /ₒ s) = weylToGrnDiscLoc n r w := by simp [weylToGrnDiscLoc_apply]
private noncomputable def conjEndAlgHom {A} [CommSemiring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] A) :
    Module.End ℂ A →ₐ[ℂ] Module.End ℂ A where
  toFun T := e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  map_one' := LinearMap.ext fun _ ↦ (by simp); map_mul' _ _ := LinearMap.ext fun _ ↦ (by simp)
  map_zero' := LinearMap.ext fun _ ↦ (by simp); map_add' _ _ := LinearMap.ext fun _ ↦ (by simp)
  commutes' _ := LinearMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]
@[simp] private lemma conjEndAlgHom_apply {A} [CommSemiring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] A)
    (T : Module.End ℂ A) (a : A) : conjEndAlgHom e T a = e (T (e.symm a)) := rfl
private lemma weyl_intertwine {n : ℕ} {A B} [CommSemiring A] [Algebra ℂ A] [CommSemiring B]
    [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (F : WeylAlgebra ℂ (Fin n) →ₐ[ℂ] Module.End ℂ B)
    (G : WeylAlgebra ℂ (Fin n) →ₐ[ℂ] Module.End ℂ A)
    (hX : ∀ i a, F (WeylAlgebra.X ℂ i) (φ a) = φ (G (WeylAlgebra.X ℂ i) a))
    (hD : ∀ i a, F (WeylAlgebra.D ℂ i) (φ a) = φ (G (WeylAlgebra.D ℂ i) a))
    (w : WeylAlgebra ℂ (Fin n)) (a : A) : F w (φ a) = φ (G w a) := by
  induction w using WeylAlgebra.induction_on generalizing a with
  | halg _ => simp [Algebra.algebraMap_eq_smul_one]
  | hX i => exact hX i a
  | hD i => exact hD i a
  | hadd _ _ ha hb => simp [ha a, hb a]
  | hmul _ _ ha hb => simp [mul_apply_eq_comp, hb a, ha]
private noncomputable def linearPullbackAlgHom {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    polyRing n →ₐ[ℂ] polyRing n := aeval fun i ↦ ∑ j : Fin n, C (A (Pi.single j 1) i) * X j
private lemma eval_linearPullbackAlgHom {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (x : Fin n → ℂ) (p : polyRing n) : eval x (linearPullbackAlgHom A p) = eval (A x) p := by
  suffices h : (aeval x).comp (linearPullbackAlgHom A) = aeval (A x) by
    simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun h p
  refine MvPolynomial.algHom_ext fun i ↦ ?_; have hx : A x i = ∑ j, A (Pi.single j 1) i * x j := by
    conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1 : ℂ) by ext; simp [Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  simp [linearPullbackAlgHom, hx]
/-- Left $G(r, n)$-action on $\mathbb{C}[x_1, \dots, x_n]$: $(g \cdot p)(x) = p(g^{-1} x)$. -/
noncomputable def grnPolyAlgEquiv (n r : ℕ) (g : grnGroup n r) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom (linearPullbackAlgHom g.1.symm.toLinearMap)
    (linearPullbackAlgHom g.1.toLinearMap)
    (AlgHom.ext fun _ ↦ MvPolynomial.funext fun _ ↦ by simp [eval_linearPullbackAlgHom])
    (AlgHom.ext fun _ ↦ MvPolynomial.funext fun _ ↦ by simp [eval_linearPullbackAlgHom])
@[simp] theorem eval_grnPolyAlgEquiv (n r : ℕ) (g : grnGroup n r) (x : Fin n → ℂ)
    (p : MvPolynomial (Fin n) ℂ) : eval x (grnPolyAlgEquiv n r g p) = eval (g.1.symm x) p :=
  eval_linearPullbackAlgHom g.1.symm.toLinearMap x p
@[simp] theorem grnPolyAlgEquiv_one (n r : ℕ) : grnPolyAlgEquiv n r 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun _ ↦ MvPolynomial.funext fun _ ↦ by simp; rfl
theorem grnPolyAlgEquiv_mul (n r : ℕ) (g h : grnGroup n r) :
    grnPolyAlgEquiv n r (g * h) = (grnPolyAlgEquiv n r h).trans (grnPolyAlgEquiv n r g) :=
  AlgEquiv.ext fun _ ↦ MvPolynomial.funext fun _ ↦ by simp; rfl
@[simp] theorem grnPolyAlgEquiv_mul_apply (n r : ℕ) (g h : grnGroup n r)
    (p : MvPolynomial (Fin n) ℂ) : grnPolyAlgEquiv n r (g * h) p =
      grnPolyAlgEquiv n r g (grnPolyAlgEquiv n r h p) := by rw [grnPolyAlgEquiv_mul]; rfl
theorem grnPolyAlgEquiv_symm (n r : ℕ) (g : grnGroup n r) :
    (grnPolyAlgEquiv n r g).symm = grnPolyAlgEquiv n r g⁻¹ := AlgEquiv.ext fun _ ↦ rfl
theorem mem_grnInvariantSubalgebra_iff_forall_grnPolyAlgEquiv {n r : ℕ}
    {p : MvPolynomial (Fin n) ℂ} : p ∈ grnInvariantSubalgebra n r ↔
      ∀ g : grnGroup n r, grnPolyAlgEquiv n r g p = p := by
  rw [mem_grnInvariantSubalgebra_iff, isGrnInvariantPoly_iff_isGrnInvariantOn,
    isGrnInvariantOn_iff_inv]
  exact ⟨fun h g ↦ MvPolynomial.funext fun x ↦ (eval_grnPolyAlgEquiv n r g x p).trans
      (h g.1 g.2 x (Set.mem_univ x)), fun h g hg x _ ↦ by simpa using congrArg (eval x) (h ⟨g, hg⟩)⟩
private noncomputable def weylMonomialHom {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    (σ : Equiv.Perm (Fin n)) : WeylAlgebra ℂ (Fin n) →ₐ[ℂ] WeylAlgebra ℂ (Fin n) :=
  WeylAlgebra.lift ℂ ⟨(fun i ↦ (((u (σ i) : ℂˣ)⁻¹ : ℂˣ) : ℂ) • WeylAlgebra.X ℂ (σ i),
    fun i ↦ ((u (σ i) : ℂˣ) : ℂ) • WeylAlgebra.D ℂ (σ i)), by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j h ↦ ?_, fun i ↦ ?_⟩ <;>
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      · simp [WeylAlgebra.X_mul_X (σ i) (σ j), mul_comm]
      · simp [WeylAlgebra.D_mul_D (σ i) (σ j), mul_comm]
      · simp [WeylAlgebra.D_mul_X_of_ne (σ.injective.ne h), mul_comm]
      · simp [WeylAlgebra.D_mul_X_self]⟩
private noncomputable def conjDer {n : ℕ} (e : polyRing n ≃ₐ[ℂ] polyRing n)
    (D : Derivation ℂ (polyRing n) (polyRing n)) : Derivation ℂ (polyRing n) (polyRing n) where
  toLinearMap := conjEndAlgHom e D.toLinearMap; map_one_eq_zero' := (by simp)
  leibniz' _ _ := by simp [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
private lemma polyEnd_weylMonomialHom {n r : ℕ} {g : grnGroup n r} (u : Fin n → rootsOfUnity r ℂ)
    (σ : Equiv.Perm (Fin n))
    (hg : ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) σ = g.1) (w : _) :
    polyEnd n (weylMonomialHom u σ w) = conjEndAlgHom (grnPolyAlgEquiv n r g) (polyEnd n w) := by
  let α := grnPolyAlgEquiv n r g; refine AlgHom.congr_fun
    ((WeylAlgebra.algHom_ext_iff (f := (polyEnd n).comp (weylMonomialHom u σ))
      (g := (conjEndAlgHom α).comp (polyEnd n))).mpr
      ⟨fun i ↦ LinearMap.ext fun p ↦ ?_, fun i ↦ LinearMap.ext fun p ↦ ?_⟩) w
  · have hXi : α (X i) = (((u (σ i) : ℂˣ)⁻¹ : ℂˣ) : ℂ) • X (σ i) := MvPolynomial.funext fun x ↦ by
      rw [eval_grnPolyAlgEquiv, MvPolynomial.eval_X, ← hg,
        ComplexReflectionGroup.monomialLinearEquiv_symm_apply, MvPolynomial.smul_eq_C_mul,
        map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp [weylMonomialHom, polyEnd, α, map_mul, hXi]
  · simp only [AlgHom.comp_apply, weylMonomialHom, WeylAlgebra.lift_D, map_smul, polyEnd,
      WeylAlgebra.toPolynomialEndAlgHom_D, LinearMap.smul_apply, MvPolynomial.weylPderiv_apply,
      conjEndAlgHom_apply]
    refine (DFunLike.congr_fun (MvPolynomial.derivation_ext (D₁ := conjDer α (pderiv i))
      (D₂ := ((u (σ i) : ℂˣ) : ℂ) • pderiv (σ i)) fun k ↦ ?_) p).symm
    have hsym : α.symm (X k) = ((u k : ℂˣ) : ℂ) • X (σ⁻¹ k) := MvPolynomial.funext fun x ↦ by
      rw [show α.symm = grnPolyAlgEquiv n r g⁻¹ from grnPolyAlgEquiv_symm n r g,
        eval_grnPolyAlgEquiv, show (g⁻¹).1.symm x = g.1 x from rfl, MvPolynomial.eval_X, ← hg,
        ComplexReflectionGroup.monomialLinearEquiv_apply, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
    change α (pderiv i (α.symm (X k))) = _; rw [hsym, Derivation.map_smul, map_smul]
    rcases eq_or_ne k (σ i) with rfl | hk; · simp
    rw [smul_apply, MvPolynomial.pderiv_X_of_ne (fun h ↦ hk (by rw [← h]; simp)),
      MvPolynomial.pderiv_X_of_ne hk]; simp
private noncomputable def grnWeylHom (n r : ℕ) (g : grnGroup n r) :=
  weylMonomialHom ((grnGroupWreathEquiv n r).symm g).left ((grnGroupWreathEquiv n r).symm g).right
private lemma polyEnd_grnWeylHom (n r : ℕ) (g : grnGroup n r) (w : WeylAlgebra ℂ (Fin n)) :
    polyEnd n (grnWeylHom n r g w) = conjEndAlgHom (grnPolyAlgEquiv n r g) (polyEnd n w) :=
  polyEnd_weylMonomialHom _ _ (congrArg (·.1) ((grnGroupWreathEquiv n r).apply_symm_apply g)) w
private lemma grnWeylHom_mul (n r : ℕ) (g h : grnGroup n r) (w : WeylAlgebra ℂ (Fin n)) :
    grnWeylHom n r g (grnWeylHom n r h w) = grnWeylHom n r (g * h) w :=
  WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n) <| LinearMap.ext fun _ ↦ by
    simp [polyEnd_grnWeylHom, grnPolyAlgEquiv_symm, ← grnPolyAlgEquiv_mul_apply]
/-- Genuine left $G(r, n)$-action on `WeylAlgebra ℂ (Fin n)`. -/
noncomputable def grnWeylAlgEquiv (n r : ℕ) (g : grnGroup n r) :
    WeylAlgebra ℂ (Fin n) ≃ₐ[ℂ] WeylAlgebra ℂ (Fin n) :=
  have h1 (w) : grnWeylHom n r 1 w = w := WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n) <|
    LinearMap.ext fun _ ↦ by simp [polyEnd_grnWeylHom]
  AlgEquiv.ofAlgHom (grnWeylHom n r g) (grnWeylHom n r g⁻¹)
    (AlgHom.ext fun _ ↦ by rw [AlgHom.comp_apply, grnWeylHom_mul, mul_inv_cancel, h1]; rfl)
    (AlgHom.ext fun _ ↦ by rw [AlgHom.comp_apply, grnWeylHom_mul, inv_mul_cancel, h1]; rfl)
theorem toPolynomialEndAlgHom_grnWeylAlgEquiv (n r : ℕ) (g : grnGroup n r)
    (w : WeylAlgebra ℂ (Fin n)) :
    WeylAlgebra.toPolynomialEndAlgHom ℂ (Fin n) (grnWeylAlgEquiv n r g w) =
      (grnPolyAlgEquiv n r g).toLinearMap ∘ₗ WeylAlgebra.toPolynomialEndAlgHom ℂ (Fin n) w ∘ₗ
        (grnPolyAlgEquiv n r g).symm.toLinearMap := polyEnd_grnWeylHom n r g w
@[simp] theorem grnWeylAlgEquiv_ofMvPolynomialX (n r : ℕ) (g : grnGroup n r)
    (p : MvPolynomial (Fin n) ℂ) : grnWeylAlgEquiv n r g (WeylAlgebra.ofMvPolynomialX ℂ (Fin n) p) =
      WeylAlgebra.ofMvPolynomialX ℂ (Fin n) (grnPolyAlgEquiv n r g p) :=
  WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n) <| LinearMap.ext fun _ ↦ by
    simp [toPolynomialEndAlgHom_grnWeylAlgEquiv, map_mul,
      WeylAlgebra.toPolynomialEndAlgHom_ofMvPolynomialX]
@[simp] theorem grnWeylAlgEquiv_one (n r : ℕ) : grnWeylAlgEquiv n r 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun _ ↦ WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n) <|
    LinearMap.ext fun _ ↦ by simp [toPolynomialEndAlgHom_grnWeylAlgEquiv]
theorem grnWeylAlgEquiv_mul (n r : ℕ) (g h : grnGroup n r) :
    grnWeylAlgEquiv n r (g * h) = (grnWeylAlgEquiv n r h).trans (grnWeylAlgEquiv n r g) :=
  AlgEquiv.ext fun w ↦ (grnWeylHom_mul n r g h w).symm
/-- Subalgebra $W_n^{G(r, n)} \subseteq W_n$ of genuinely $G(r, n)$-invariant operators. -/
@[expose] noncomputable def grnInvariantWeylSubalgebra (n r : ℕ) :
    Subalgebra ℂ (WeylAlgebra ℂ (Fin n)) where
  carrier := {w | ∀ g : grnGroup n r, grnWeylAlgEquiv n r g w = w}
  algebraMap_mem' c g := (grnWeylAlgEquiv n r g).commutes c
  mul_mem' ha hb g := (by simp [ha g, hb g]); add_mem' ha hb g := (by simp [ha g, hb g])
@[simp] theorem mem_grnInvariantWeylSubalgebra_iff {n r : ℕ} {w : WeylAlgebra ℂ (Fin n)} :
    w ∈ grnInvariantWeylSubalgebra n r ↔ ∀ g : grnGroup n r, grnWeylAlgEquiv n r g w = w := Iff.rfl
/-- Every $g \in G(r, n)$ scales `discGrn n r ℂ` by a unit $\chi \in \mathbb{C}^\times$. -/
theorem exists_unit_grnPolyAlgEquiv_discGrn (n r : ℕ) (g : grnGroup n r) :
    ∃ χ : ℂˣ, grnPolyAlgEquiv n r g (discGrn n r ℂ) = (χ : ℂ) • discGrn n r ℂ := by
  rcases mem_grnGroup_iff.mp (g⁻¹).2 with ⟨u, σ, hinv⟩
  let F := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let ord (τ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :=
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  let sgn (p : Fin n × Fin n) : ℂˣ := if σ⁻¹ p.1 < σ⁻¹ p.2 then 1 else -1
  have hmem (τ : Equiv.Perm (Fin n)) {p} (hp : p ∈ F) : ord τ p ∈ F := by
    rw [Finset.mem_filter] at hp ⊢; refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [ord]
    split_ifs with hlt; exacts [hlt, lt_of_le_of_ne (not_lt.mp hlt) (τ.injective.ne hp.2.ne).symm]
  have hord (τ : Equiv.Perm (Fin n)) {p} (hp : p ∈ F) : ord τ⁻¹ (ord τ p) = p := by
    have hlt := (Finset.mem_filter.mp hp).2; dsimp only [ord]; split_ifs with _ h2 h2
    exacts [by simp, absurd hlt (by simpa [Equiv.Perm.inv_def] using h2),
      absurd hlt.asymm (by simpa [Equiv.Perm.inv_def] using h2), by simp [Equiv.Perm.inv_def]]
  refine ⟨(∏ i : Fin n, (u i : ℂˣ) ^ (r - 1)) * ∏ p ∈ F, sgn p, MvPolynomial.funext fun x ↦ ?_⟩
  rw [eval_grnPolyAlgEquiv, show g.1.symm = (g⁻¹).1 from rfl, ← hinv, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, eval_discGrn, eval_discGrn]
  let g_x := ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) σ x
  have hpow1 (k : Fin n) : ((u k : ℂˣ) : ℂ) ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (u k : ℂˣ)).mp (u k).2, Units.val_one]
  have hp1 : ∏ i, g_x i ^ (r - 1) = (↑(∏ i, (u i : ℂˣ) ^ (r - 1)) : ℂ) * ∏ i, x i ^ (r - 1) := by
    simp only [g_x, ComplexReflectionGroup.monomialLinearEquiv_apply, mul_pow,
      Finset.prod_mul_distrib, ← Units.coeHom_apply, map_prod, map_pow]
    exact congrArg _ (Fintype.prod_equiv σ⁻¹ _ _ fun _ ↦ rfl)
  have hp2 : ∏ p ∈ F, (g_x p.1 ^ r - g_x p.2 ^ r) =
      (↑(∏ p ∈ F, sgn p) : ℂ) * ∏ q ∈ F, (x q.1 ^ r - x q.2 ^ r) := by
    rw [Finset.prod_congr rfl (fun p _ ↦ show g_x p.1 ^ r - g_x p.2 ^ r =
        (sgn p : ℂ) * (x (ord σ⁻¹ p).1 ^ r - x (ord σ⁻¹ p).2 ^ r) by
      simp only [g_x, ComplexReflectionGroup.monomialLinearEquiv_apply, mul_pow, hpow1, one_mul,
        sgn, ord]; split_ifs <;> simp), Finset.prod_mul_distrib, ← Units.coeHom_apply, map_prod]
    exact congrArg _ (Finset.prod_bij' (fun p _ ↦ ord σ⁻¹ p) (fun q _ ↦ ord σ q)
      (fun _ hp ↦ hmem σ⁻¹ hp) (fun _ hq ↦ hmem σ hq)
      (fun _ hp ↦ inv_inv σ ▸ hord σ⁻¹ hp) (fun _ hq ↦ hord σ hq) fun _ _ ↦ rfl)
  change (∏ i, g_x i ^ (r - 1)) * ∏ p ∈ F, (g_x p.1 ^ r - g_x p.2 ^ r) = _
  rw [hp1, hp2]; push_cast; ring
private noncomputable def grnLocAwayHom (n r : ℕ) (g : grnGroup n r) :
    locAlg n r →ₐ[ℂ] locAlg n r :=
  IsLocalization.Away.liftAlgHom (discGrn n r ℂ)
    (f := (IsScalarTower.toAlgHom ℂ (polyRing n) (locAlg n r)).comp
      (grnPolyAlgEquiv n r g).toAlgHom) <| by
    obtain ⟨χ, hχ⟩ := exists_unit_grnPolyAlgEquiv_discGrn n r g
    change IsUnit (algebraMap (polyRing n) (locAlg n r) (grnPolyAlgEquiv n r g (discGrn n r ℂ)))
    rw [hχ, MvPolynomial.smul_eq_C_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (polyRing n) (locAlg n r)]
    exact (χ.isUnit.map (algebraMap ℂ _)).mul (IsLocalization.Away.algebraMap_isUnit _)
/-- Induced $G(r, n)$-action on `Localization.Away (discGrn n r ℂ)`. -/
noncomputable def grnLocAwayAlgEquiv (n r : ℕ) (g : grnGroup n r) :
    Localization.Away (discGrn n r ℂ) ≃ₐ[ℂ] Localization.Away (discGrn n r ℂ) :=
  have h (a b) (hab : a * b = 1) : (grnLocAwayHom n r a).comp (grnLocAwayHom n r b) = .id ℂ _ :=
    AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers (discGrn n r ℂ))
      (RingHom.ext fun _ ↦ by simp [grnLocAwayHom, ← grnPolyAlgEquiv_mul_apply, hab])
  AlgEquiv.ofAlgHom _ _ (h g g⁻¹ (mul_inv_cancel g)) (h g⁻¹ g (inv_mul_cancel g))
@[simp] theorem grnLocAwayAlgEquiv_algebraMap (n r : ℕ) (g : grnGroup n r)
    (p : MvPolynomial (Fin n) ℂ) : grnLocAwayAlgEquiv n r g (algebraMap _ _ p) =
      algebraMap _ _ (grnPolyAlgEquiv n r g p) := by simp [grnLocAwayAlgEquiv, grnLocAwayHom]
theorem grnLocAwayAlgEquiv_symm (n r : ℕ) (g : grnGroup n r) :
    (grnLocAwayAlgEquiv n r g).symm = grnLocAwayAlgEquiv n r g⁻¹ := AlgEquiv.ext fun _ ↦ rfl
private lemma grnDiscWeylLoc_algHom_ext {n r : ℕ} [NeZero r] {B} [Ring B] [Algebra ℂ B]
    {f₁ f₂ : GrnDiscWeylLoc n r →ₐ[ℂ] B}
    (h : ∀ w, f₁ (weylToGrnDiscLoc n r w) = f₂ (weylToGrnDiscLoc n r w)) : f₁ = f₂ := by
  ext z; induction z using OreLocalization.ind with | _ w s =>
  refine ((OreLocalization.numeratorUnit s).isUnit.map f₁).mul_left_cancel ?_
  change f₁ (weylToGrnDiscLoc n r s.1) * _ = f₁ (weylToGrnDiscLoc n r s.1) * _
  rw [← map_mul, mul_oreDiv_eq, h w, ← mul_oreDiv_eq w s, map_mul, h s.1]
private noncomputable def grnLocWeylHom (n r : ℕ) [NeZero r] (g : grnGroup n r) :
    GrnDiscWeylLoc n r →ₐ[ℂ] GrnDiscWeylLoc n r :=
  let F := (weylToGrnDiscLoc n r).comp (grnWeylAlgEquiv n r g).toAlgHom; let d0 := discGrn n r ℂ
  let χ := (exists_unit_grnPolyAlgEquiv_discGrn n r g).choose
  let U₀ : (GrnDiscWeylLoc n r)ˣ := Units.map (algebraMap ℂ (GrnDiscWeylLoc n r)).toMonoidHom χ *
    OreLocalization.numeratorUnit ⟨wx n d0, mem_discPowSubmonoid_iff.mpr ⟨1, pow_one _⟩⟩
  let ex (s : discPowSubmonoid n r) : ℕ := (mem_discPowSubmonoid_iff.mp s.2).choose
  have hs_eq (s) : ((U₀ ^ ex s : (GrnDiscWeylLoc n r)ˣ) : GrnDiscWeylLoc n r) = F s.1 := by
    have hU : (U₀ : GrnDiscWeylLoc n r) = F (wx n d0) := by
      change _ = weylToGrnDiscLoc n r (grnWeylAlgEquiv n r g (wx n d0))
      rw [grnWeylAlgEquiv_ofMvPolynomialX, (exists_unit_grnPolyAlgEquiv_discGrn n r g).choose_spec,
        map_smul, map_smul, Algebra.smul_def]; rfl
    rw [Units.val_pow_eq_pow_val, hU, ← map_pow F, (mem_discPowSubmonoid_iff.mp s.2).choose_spec]
  { __ := OreLocalization.universalHom F.toRingHom
      { toFun s := U₀ ^ ex s, map_one' := Units.ext (by simp [hs_eq])
        map_mul' _ _ := Units.ext (by simp [hs_eq]) } fun s ↦ (hs_eq s).symm
    commutes' c := by
      change OreLocalization.universalHom F.toRingHom _ _
        (OreLocalization.numeratorHom (algebraMap ℂ (WeylAlgebra ℂ (Fin n)) c)) = _
      rw [OreLocalization.universalHom_commutes]; exact F.commutes c }
private lemma grnLocWeylHom_apply (n r : ℕ) [NeZero r] (g : grnGroup n r) (w : _) :
    grnLocWeylHom n r g (weylToGrnDiscLoc n r w) = weylToGrnDiscLoc n r (grnWeylAlgEquiv n r g w) :=
  OreLocalization.universalHom_commutes _ _ _
/-- Induced genuine left $G(r, n)$-action on $(W_n)_{\mathrm{disc}_{G(r, n)}}$. -/
noncomputable def grnLocWeylAlgEquiv (n r : ℕ) [NeZero r] (g : grnGroup n r) :
    GrnDiscWeylLoc n r ≃ₐ[ℂ] GrnDiscWeylLoc n r :=
  have h (a b) (hab : a * b = 1) : (grnLocWeylHom n r a).comp (grnLocWeylHom n r b) = .id ℂ _ :=
    grnDiscWeylLoc_algHom_ext fun _ ↦ by
      rw [AlgHom.comp_apply, grnLocWeylHom_apply, grnLocWeylHom_apply, ← AlgEquiv.trans_apply,
        ← grnWeylAlgEquiv_mul, hab, grnWeylAlgEquiv_one]; rfl
  AlgEquiv.ofAlgHom _ _ (h g g⁻¹ (mul_inv_cancel g)) (h g⁻¹ g (inv_mul_cancel g))
@[simp] theorem grnLocWeylAlgEquiv_oreDiv_one (n r : ℕ) [NeZero r] (g : grnGroup n r)
    (w : WeylAlgebra ℂ (Fin n)) : grnLocWeylAlgEquiv n r g (w /ₒ (1 : discPowSubmonoid n r)) =
      (grnWeylAlgEquiv n r g w) /ₒ (1 : discPowSubmonoid n r) := grnLocWeylHom_apply n r g w
theorem grnLocWeylAlgEquiv_weylToGrnDiscLoc (n r : ℕ) [NeZero r] (g : grnGroup n r)
    (w : WeylAlgebra ℂ (Fin n)) : grnLocWeylAlgEquiv n r g (weylToGrnDiscLoc n r w) =
      weylToGrnDiscLoc n r (grnWeylAlgEquiv n r g w) := grnLocWeylHom_apply n r g w
private lemma grnDiscLocToLocAway_weylToGrnDiscLoc_algebraMap (n r : ℕ) [NeZero r] (w : _)
    (p : polyRing n) : grnDiscLocToLocAway n r (weylToGrnDiscLoc n r w) (algebraMap _ _ p) =
      algebraMap _ _ (polyEnd n w p) :=
  weyl_intertwine (IsScalarTower.toAlgHom ℂ (polyRing n) (locAlg n r))
    ((grnDiscLocToLocAway n r).comp (weylToGrnDiscLoc n r)) (polyEnd n)
    (fun i _ ↦ by
      change grnDiscLocToLocAway n r (weylToGrnDiscLoc n r (WeylAlgebra.X ℂ i)) _ = _
      rw [← WeylAlgebra.ofMvPolynomialX_X ℂ i, grnDiscLocToLocAway_ofMvPolynomialX]; simp)
    (fun i a ↦ by
      change grnDiscLocToLocAway n r (weylToGrnDiscLoc n r (WeylAlgebra.D ℂ i))
        (algebraMap _ _ a) = algebraMap _ _ (polyEnd n (WeylAlgebra.D ℂ i) a)
      rw [grnDiscLocToLocAway_D_algebraMap]; simp) w p
/-- `grnDiscLocToLocAway n r` intertwines `grnLocWeylAlgEquiv` with `grnLocAwayAlgEquiv`. -/
theorem grnDiscLocToLocAway_grnLocWeylAlgEquiv (n r : ℕ) [NeZero r] (g : grnGroup n r)
    (z : GrnDiscWeylLoc n r) : grnDiscLocToLocAway n r (grnLocWeylAlgEquiv n r g z) =
      (grnLocAwayAlgEquiv n r g).toLinearMap ∘ₗ grnDiscLocToLocAway n r z ∘ₗ
        (grnLocAwayAlgEquiv n r g).symm.toLinearMap := by
  let α := grnLocAwayAlgEquiv n r g; let R0 := (conjEndAlgHom α).comp (grnDiscLocToLocAway n r)
  let L0 := (grnDiscLocToLocAway n r).comp (grnLocWeylAlgEquiv n r g).toAlgHom; change L0 z = R0 z
  let invU (t : discPowSubmonoid n r) : GrnDiscWeylLoc n r := ↑(OreLocalization.numeratorUnit t)⁻¹
  have hwx (q) : L0 (weylToGrnDiscLoc n r (wx n q)) = R0 (weylToGrnDiscLoc n r (wx n q)) := by
    change grnDiscLocToLocAway n r (grnLocWeylAlgEquiv n r g (weylToGrnDiscLoc n r (wx n q))) =
      conjEndAlgHom α (grnDiscLocToLocAway n r (weylToGrnDiscLoc n r (wx n q)))
    rw [grnLocWeylAlgEquiv_weylToGrnDiscLoc, grnWeylAlgEquiv_ofMvPolynomialX,
      grnDiscLocToLocAway_ofMvPolynomialX, grnDiscLocToLocAway_ofMvPolynomialX]
    exact LinearMap.ext fun _ ↦ by simp [α, map_mul]
  have hu (t : discPowSubmonoid n r) : L0 (invU t) = R0 (invU t) := by
    let ut := OreLocalization.numeratorUnit t; obtain ⟨m, hm⟩ := mem_discPowSubmonoid_iff.mp t.2
    have hut : L0 ut = R0 ut := by
      change L0 (weylToGrnDiscLoc n r t.1) = R0 (weylToGrnDiscLoc n r t.1)
      rw [← hm, ← map_pow]; exact hwx _
    exact (ut.isUnit.map L0).mul_left_cancel
      (by rw [← map_mul, Units.mul_inv, map_one, hut, ← map_mul, Units.mul_inv, map_one])
  have hone (z' : GrnDiscWeylLoc n r) : L0 z' 1 = R0 z' 1 := by
    induction z' using OreLocalization.ind with | _ w t =>
    have hdiv : w /ₒ t = invU t * weylToGrnDiscLoc n r w :=
      (OreLocalization.numeratorUnit t).isUnit.mul_left_cancel
        (by rw [← mul_assoc, Units.mul_inv, one_mul]; exact mul_oreDiv_eq w t)
    have hw1 : L0 (weylToGrnDiscLoc n r w) 1 = R0 (weylToGrnDiscLoc n r w) 1 := by
      change grnDiscLocToLocAway n r (grnLocWeylAlgEquiv n r g (weylToGrnDiscLoc n r w)) 1 =
        α (grnDiscLocToLocAway n r (weylToGrnDiscLoc n r w) (α.symm 1))
      rw [map_one α.symm, ← map_one (algebraMap (polyRing n) (locAlg n r)),
        grnLocWeylAlgEquiv_weylToGrnDiscLoc, grnDiscLocToLocAway_weylToGrnDiscLoc_algebraMap,
        grnDiscLocToLocAway_weylToGrnDiscLoc_algebraMap]
      simp [α, polyEnd, toPolynomialEndAlgHom_grnWeylAlgEquiv]
    rw [hdiv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hu t, hw1]
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (discGrn n r ℂ)) (α.symm y)
  obtain ⟨k, hk⟩ := s.2; let t : discPowSubmonoid n r :=
    ⟨wx n s.1, mem_discPowSubmonoid_iff.mpr ⟨k, by rw [← hk, map_pow]⟩⟩
  let z₀ := invU t * weylToGrnDiscLoc n r (wx n p)
  have hz₀ : L0 z₀ = R0 z₀ := by rw [map_mul, map_mul, hu t, hwx p]
  have hy₀ : R0 z₀ 1 = y := by
    have h1 : grnDiscLocToLocAway n r z₀ 1 = α.symm y :=
      (IsLocalization.map_units (locAlg n r) s).mul_left_cancel <| by
        change (LinearMap.mulLeft ℂ (algebraMap (polyRing n) (locAlg n r) s.1) *
          grnDiscLocToLocAway n r z₀) 1 = algebraMap (polyRing n) (locAlg n r) s.1 * α.symm y
        rw [← grnDiscLocToLocAway_ofMvPolynomialX n r s.1]
        change (grnDiscLocToLocAway n r (OreLocalization.numeratorUnit t) *
          grnDiscLocToLocAway n r z₀) 1 = _
        rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul, grnDiscLocToLocAway_ofMvPolynomialX,
          LinearMap.mulLeft_apply, mul_one, mul_comm, hps]
    simp [R0, α, h1]
  simpa only [map_mul L0 z z₀, map_mul R0 z z₀, mul_apply_eq_comp, hz₀, hy₀] using hone (z * z₀)
/-- Subalgebra $((W_n)_{\mathrm{disc}_{G(r, n)}})^{G(r, n)}$ of invariant localized operators. -/
@[expose] noncomputable def grnInvariantLocWeylSubalgebra (n r : ℕ) [NeZero r] :
    Subalgebra ℂ (GrnDiscWeylLoc n r) where
  carrier := {z | ∀ g : grnGroup n r, grnLocWeylAlgEquiv n r g z = z}
  algebraMap_mem' c g := (grnLocWeylAlgEquiv n r g).commutes c
  mul_mem' ha hb g := (by simp [ha g, hb g]); add_mem' ha hb g := (by simp [ha g, hb g])
@[simp] theorem mem_grnInvariantLocWeylSubalgebra_iff {n r : ℕ} [NeZero r]
    {z : GrnDiscWeylLoc n r} : z ∈ grnInvariantLocWeylSubalgebra n r ↔
      ∀ g : grnGroup n r, grnLocWeylAlgEquiv n r g z = z := Iff.rfl
theorem comap_weylToGrnDiscLoc_grnInvariantLocWeylSubalgebra (n r : ℕ) [NeZero r] :
    (grnInvariantLocWeylSubalgebra n r).comap (weylToGrnDiscLoc n r) =
      grnInvariantWeylSubalgebra n r := by
  ext; simp only [Subalgebra.mem_comap, mem_grnInvariantLocWeylSubalgebra_iff,
    grnLocWeylAlgEquiv_weylToGrnDiscLoc, (weylToGrnDiscLoc_injective n r).eq_iff,
    mem_grnInvariantWeylSubalgebra_iff]
private lemma locAway_eq_zero_of_evalAway_eq_zero {n r : ℕ} [NeZero r] {y : locAlg n r}
    (hy : ∀ (x : Fin n → ℂ) (hx : x ∈ distinctPowDomain n r), evalAway hx y = 0) : y = 0 := by
  obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalization.surj (Submonoid.powers (discGrn n r ℂ)) y
  have hq0 : q = 0 := mvPolynomial_eq_of_eval_distinctPowDomain (NeZero.one_le (n := r))
    fun x hx ↦ by simpa [hy x hx] using (congrArg (evalAway hx) hqs).symm
  rw [hq0, map_zero] at hqs; exact (IsLocalization.map_units _ s).mul_left_eq_zero.mp hqs
private lemma grnDiscWeylLoc_eq_zero_of_set_vanish {n r : ℕ} [NeZero r] {S : Set (polyRing n)}
    (hvan : ∀ w, (∀ p ∈ S, polyEnd n w p = 0) → w = 0) {z : GrnDiscWeylLoc n r}
    (hz : ∀ p ∈ S, grnDiscLocToLocAway n r z (algebraMap _ _ p) = 0) : z = 0 := by
  have hinj : Function.Injective (algebraMap (polyRing n) (locAlg n r)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (discGrn_ne_zero n r NeZero.one_le ℂ)))
  induction z using OreLocalization.ind with | _ w s =>
  have hw0 : w = 0 := hvan w fun p hp ↦ hinj <| by
    rw [map_zero, ← grnDiscLocToLocAway_weylToGrnDiscLoc_algebraMap, ← mul_oreDiv_eq w s,
      map_mul, mul_apply_eq_comp, hz p hp, map_zero]
  rw [hw0, OreLocalization.zero_oreDiv']
theorem grnDualCoordLoc_mem_grnInvariantLocWeylSubalgebra (n r : ℕ) [NeZero r] (j : Fin n) :
    grnDualCoordLoc n r j ∈ grnInvariantLocWeylSubalgebra n r :=
  mem_grnInvariantLocWeylSubalgebra_iff.mpr fun g ↦ by
    rw [grnDualCoordLoc_def, grnLocWeylAlgEquiv_weylToGrnDiscLoc, grnWeylAlgEquiv_ofMvPolynomialX,
      (mem_grnInvariantSubalgebra_iff_forall_grnPolyAlgEquiv.mp
        (grnDualCoord_isGrnInvariantPoly n (j.1 + 1) r)) g]
theorem grnSymmDiffOpLoc_mem_grnInvariantLocWeylSubalgebra (n r : ℕ) [NeZero r] (d : Fin n) :
    grnSymmDiffOpLoc n r d ∈ grnInvariantLocWeylSubalgebra n r := by
  rw [mem_grnInvariantLocWeylSubalgebra_iff]; intro g; rw [← sub_eq_zero]
  refine grnDiscWeylLoc_eq_zero_of_set_vanish (S := Set.univ)
    (fun w hw ↦ WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n) <| by
      rw [map_zero]; exact LinearMap.ext fun p ↦ hw p trivial)
    fun p _ ↦ locAway_eq_zero_of_evalAway_eq_zero fun x hx ↦ ?_
  let hx' := isGrnStable_distinctPowDomain n r _ (g⁻¹).2 x hx
  have heq : (evalAway hx).toRingHom.comp (grnLocAwayAlgEquiv n r g).toRingHom =
      (evalAway hx').toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (discGrn n r ℂ)) <| RingHom.ext fun q ↦ by
      change evalAway hx (grnLocAwayAlgEquiv n r g (algebraMap _ _ q)) = evalAway hx' _
      rw [grnLocAwayAlgEquiv_algebraMap, evalAway_algebraMap, evalAway_algebraMap,
        eval_grnPolyAlgEquiv]; rfl
  rw [map_sub, LinearMap.sub_apply, map_sub, grnDiscLocToLocAway_grnLocWeylAlgEquiv,
    LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, grnLocAwayAlgEquiv_symm, grnLocAwayAlgEquiv_algebraMap,
    show evalAway hx (grnLocAwayAlgEquiv n r g _) = evalAway hx' _ from RingHom.congr_fun heq _,
    evalAway_grnDiscLocToLocAway_grnSymmDiffOpLoc, evalAway_grnDiscLocToLocAway_grnSymmDiffOpLoc,
    show (fun y ↦ eval y (grnPolyAlgEquiv n r g⁻¹ p)) = fun y ↦ eval (g.1 y) p from
      funext fun y ↦ by rw [eval_grnPolyAlgEquiv]; rfl]
  have hsym := (isGrnSymmetricOpOn_iff.mp
    (isGrnSymmetricOpOn_grnSymmDiffOp (d := d.1 + 1) (NeZero.one_le (n := r)) Set.univ))
    g.1 g.2 (fun y ↦ eval (g.1 y) p) x (Set.mem_univ x)
  rw [show (fun z ↦ eval (g.1 (g.1⁻¹ z)) p) = fun z ↦ eval z p from funext fun z ↦ by
    change eval ((g.1 * g.1⁻¹) z) p = _; rw [mul_inv_cancel]; rfl] at hsym
  exact sub_eq_zero.mpr hsym.symm
/-- **Right inclusion**: $\mathcal{W}_n \subseteq ((W_n)_{\mathrm{disc}_{G(r, n)}})^{G(r, n)}$. -/
theorem weylSubalgebraGrn_le_grnInvariantLocWeylSubalgebra (n r : ℕ) [NeZero r] :
    weylSubalgebraGrn n r ≤ grnInvariantLocWeylSubalgebra n r := by
  rw [weylSubalgebraGrn_def, Algebra.adjoin_le_iff]; rintro _ (⟨j, rfl⟩ | ⟨d, rfl⟩)
  exacts [grnDualCoordLoc_mem_grnInvariantLocWeylSubalgebra n r j,
    grnSymmDiffOpLoc_mem_grnInvariantLocWeylSubalgebra n r d]
private lemma mem_poly_diffOp_zero_of_comm_X {n : ℕ} {D : Module.End ℂ (polyRing n)}
    (hX : ∀ i : Fin n, smulCommutator ℂ (X i : polyRing n) D = 0) : D ∈ polyDiffOp n 0 :=
  mem_differentialOperators_zero_iff_smulCommutator.mpr fun a ↦ by
    induction a using MvPolynomial.induction_on with
    | C _ => rw [← MvPolynomial.algebraMap_eq, smulCommutator_algebraMap]; rfl
    | add _ _ hp hq => rw [smulCommutator_add, LinearMap.add_apply, hp, hq, add_zero]
    | mul_X _ i hp => rw [smulCommutator_mul, hX i, hp]; simp
private lemma mem_poly_diffOp_succ_of_comm_X {n m : ℕ} {D : Module.End ℂ (polyRing n)}
    (hX : ∀ i, smulCommutator ℂ (X i : polyRing n) D ∈ polyDiffOp n m) :
    D ∈ polyDiffOp n (m + 1) := by
  have hstab (b : polyRing n) {E} (hE : E ∈ polyDiffOp n m) :
      smulCommutator ℂ b E ∈ polyDiffOp n m := by
    rcases m with _ | k; · simp [smulCommutator_eq_zero_of_mem_differentialOperators_zero hE]
    exact differentialOperators_le_succ k (smulCommutator_mem_differentialOperators hE b)
  refine mem_differentialOperators_succ_iff.mpr fun a ↦ ?_
  induction a using MvPolynomial.induction_on with
  | C _ => rw [← MvPolynomial.algebraMap_eq, smulCommutator_algebraMap]; exact Submodule.zero_mem _
  | add _ _ hp hq => rw [smulCommutator_add]; exact Submodule.add_mem _ hp hq
  | mul_X p i hp => rw [smulCommutator_mul]; exact Submodule.add_mem _ (Submodule.add_mem _
      (smul_mem_differentialOperators p (hX i)) (smul_mem_differentialOperators _ hp)) (hstab _ hp)
private noncomputable def eulerDiffOp {n : ℕ} (T : Module.End ℂ (polyRing n)) :
    Module.End ℂ (polyRing n) := ∑ i : Fin n, smulCommutator ℂ (X i : polyRing n) T * weylPderiv ℂ i
private lemma smulCommutator_X_eulerDiffOp {n : ℕ} (j : Fin n) (T : Module.End ℂ (polyRing n)) :
    smulCommutator ℂ (X j : polyRing n) (eulerDiffOp T) = smulCommutator ℂ (X j : polyRing n) T +
      eulerDiffOp (smulCommutator ℂ (X j : polyRing n) T) := by
  have hpd (i) : smulCommutator ℂ (X j : polyRing n) (weylPderiv ℂ i) = if i = j then 1 else 0 :=
    LinearMap.ext fun _ ↦ by
      rcases eq_or_ne i j with rfl | hij <;>
        [simp; simp [MvPolynomial.pderiv_X_of_ne hij.symm, hij]]
  have hmul (A B : Module.End ℂ (polyRing n)) : A * B = A ∘ₗ B := rfl
  simp only [eulerDiffOp, map_sum, hmul, smulCommutator_comp, hpd, Finset.sum_add_distrib]; congr 1
  · simp_rw [← hmul, mul_ite, mul_one, mul_zero]; simp
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [smulCommutator_comm]
/-- Finite-order Grothendieck differential operators on $\mathbb{C}[x]$ lie in `weylAlgebra`. -/
theorem mem_weylAlgebra_of_mem_differentialOperators {n m : ℕ}
    {S : Module.End ℂ (MvPolynomial (Fin n) ℂ)} (hS : S ∈ differentialOperators ℂ
      (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) m) :
    S ∈ weylAlgebra ℂ (Fin n) := by
  have hsub {k : ℕ} {T : Module.End ℂ (polyRing n)} (hT : T ∈ polyDiffOp n (k + 1)) :
      ((k + 1 : ℂ) • T - eulerDiffOp T) ∈ polyDiffOp n k := by
    induction k generalizing T with
    | zero =>
      refine mem_poly_diffOp_zero_of_comm_X fun j ↦ ?_
      have hj0 := smulCommutator_mem_differentialOperators hT (X j : polyRing n)
      rw [Nat.cast_zero, zero_add, one_smul, map_sub, smulCommutator_X_eulerDiffOp,
        sub_add_cancel_left]
      simp [eulerDiffOp, smulCommutator_eq_zero_of_mem_differentialOperators_zero hj0]
    | succ k ih =>
      refine mem_poly_diffOp_succ_of_comm_X fun j ↦ ?_
      let D_j := smulCommutator ℂ (X j : polyRing n) T
      rw [map_sub, map_smul, smulCommutator_X_eulerDiffOp, show (↑(k + 1) + 1 : ℂ) • D_j -
        (D_j + eulerDiffOp D_j) = (k + 1 : ℂ) • D_j - eulerDiffOp D_j by
          push_cast; rw [add_smul, one_smul]; abel]
      exact ih (smulCommutator_mem_differentialOperators hT (X j : polyRing n))
  let W := weylAlgebra ℂ (Fin n)
  induction m generalizing S with
  | zero =>
    rw [show S = LinearMap.mulLeft ℂ (S 1) from LinearMap.ext fun p ↦ by
      simpa [mul_comm] using (mem_differentialOperators_zero_iff.mp hS) p 1]
    exact MvPolynomial.mulLeft_mem_weylAlgebra ℂ (S 1)
  | succ m ih =>
    have heul : eulerDiffOp S ∈ W := W.sum_mem fun i _ ↦ W.mul_mem
      (ih (smulCommutator_mem_differentialOperators hS (X i : polyRing n)))
      (MvPolynomial.weylPderiv_mem_weylAlgebra ℂ i)
    rw [show S = (m + 1 : ℂ)⁻¹ • (((m + 1 : ℂ) • S - eulerDiffOp S) + eulerDiffOp S) by
      rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m), one_smul]]
    exact Subalgebra.smul_mem W (W.add_mem (ih (hsub hS)) heul) _
private lemma mem_polyDiffOp_zero_of_comm_grnInvariant {n r k : ℕ} [NeZero r]
    {E : Module.End ℂ (polyRing n)} (hE : E ∈ polyDiffOp n k)
    (hcomm : ∀ b ∈ grnInvariantSubalgebra n r, smulCommutator ℂ b E = 0) : E ∈ polyDiffOp n 0 := by
  induction k generalizing E with
  | zero => exact hE
  | succ k ih =>
    have hX0 (j : Fin n) : smulCommutator ℂ (X j : polyRing n) E ∈ polyDiffOp n 0 :=
      ih (smulCommutator_mem_differentialOperators hE (X j : _)) fun b hb ↦ by
        rw [smulCommutator_comm, hcomm b hb, map_zero]
    let δ : Derivation ℂ (polyRing n) (polyRing n) :=
      (differentialOperatorsOneEquiv ℂ _ _ ⟨E, mem_poly_diffOp_succ_of_comm_X hX0⟩).1
    let c (j : Fin n) : polyRing n := δ (X j)
    let u (m : Fin n) : polyRing n := grnDualCoord n (m.1 + 1) r ℂ
    have hsum_app (p : polyRing n) : (∑ j, c j • pderiv j) p = ∑ j, c j * pderiv j p := by simp
    have hδ : δ = ∑ j, c j • pderiv j := MvPolynomial.derivation_ext fun l ↦ by
      rw [hsum_app, Finset.sum_eq_single l (fun j _ hne ↦ by
        simp [MvPolynomial.pderiv_X_of_ne hne.symm]) (by simp)]; simp [c]
    have hU (m : Fin n) : ∑ j, pderiv j (u m) * c j = 0 := by
      have hm : δ (u m) = 0 := by
        simpa [δ, differentialOperatorsOneEquiv_apply_fst_apply] using LinearMap.congr_fun
          (hcomm (u m) (grnDualCoord_isGrnInvariantPoly n (m.1 + 1) r)) (1 : polyRing n)
      rw [hδ, hsum_app] at hm; simpa [mul_comm] using hm
    refine mem_poly_diffOp_zero_of_comm_X fun i ↦ ?_
    have hci : c i = 0 := mvPolynomial_eq_of_eval_distinctPowDomain (NeZero.one_le (n := r))
      fun x hx ↦ by
        let v (j : Fin n) : ℂ := eval x (c j)
        have hJx : (jacobiMatrixAt u x).mulVec v = 0 := by
          ext m; simpa [u, v, Matrix.mulVec, dotProduct, jacobiMatrixAt_apply] using
            congrArg (eval x) (hU m)
        have hv0 : v = 0 := (grnDualCoordMap_fderiv_bijective (NeZero.one_le (n := r)) hx).1 <| by
          rw [show grnDualCoordMap n r = fun y k ↦ eval y (u k) from
            funext fun y ↦ funext fun k ↦ grnDualCoordMap_apply n r y k]
          change (fderiv ℂ (fun y k ↦ eval y (u k)) x).toLinearMap v =
            (fderiv ℂ (fun y k ↦ eval y (u k)) x).toLinearMap 0
          rw [fderiv_eval_family u x, Matrix.mulVecLin_apply, hJx, map_zero]
        simpa [v] using congrFun hv0 i
    have h1 : smulCommutator ℂ (X i : polyRing n) E 1 = 0 := by
      simpa [c, δ, differentialOperatorsOneEquiv_apply_fst_apply] using hci
    exact LinearMap.ext fun p ↦ by
      simpa [h1] using (mem_differentialOperators_zero_iff.mp (hX0 i)) p 1
private lemma poly_diffOp_eq_zero_of_grnInvariant_eq_zero {n r M : ℕ} [NeZero r]
    {R : Module.End ℂ (polyRing n)} (hR : R ∈ polyDiffOp n M)
    (hB : ∀ b ∈ grnInvariantSubalgebra n r, R b = 0) : R = 0 := by
  have hz {E : Module.End ℂ (polyRing n)} (h0 : E ∈ polyDiffOp n 0) (h1 : E 1 = 0) : E = 0 :=
    LinearMap.ext fun p ↦ by simpa [h1] using (mem_differentialOperators_zero_iff.mp h0) p 1
  induction M generalizing R with
  | zero => exact hz hR (hB 1 (Subalgebra.one_mem _))
  | succ M ih =>
    refine hz (mem_polyDiffOp_zero_of_comm_grnInvariant (r := r) hR fun b hb ↦ ?_)
      (hB 1 (Subalgebra.one_mem _))
    exact ih (smulCommutator_mem_differentialOperators hR b) fun b' hb' ↦ by
      simp [smulCommutator_apply_apply, smul_eq_mul,
        hB (b * b') ((grnInvariantSubalgebra n r).mul_mem hb hb'), hB b' hb']
/-- Left inclusion of invariant differential operators: $W_n^{G(r, n)} \subseteq \mathcal{W}_n$. -/
theorem map_grnInvariantWeylSubalgebra_le_weylSubalgebraGrn (n r : ℕ) [NeZero r] :
    Subalgebra.map (weylToGrnDiscLoc n r) (grnInvariantWeylSubalgebra n r) ≤
      weylSubalgebraGrn n r := by
  rintro _ ⟨w, hw, rfl⟩; let B := grnInvariantSubalgebra n r; let T := polyEnd n w
  have hord (u : WeylAlgebra ℂ (Fin n)) : ∃ k, polyEnd n u ∈ polyDiffOp n k :=
    (Submodule.mem_iSup_of_directed _ (differentialOperators_mono (R := ℂ) (A := polyRing n)
      (M := polyRing n) (N := polyRing n)).directed_le).mp
      (MvPolynomial.weylAlgebra_le_iSup_differentialOperators ℂ (Fin n)
        (WeylAlgebra.range_toPolynomialEndAlgHom ℂ (Fin n) ▸ ⟨u, rfl⟩))
  have hT_inv {p} (hp : p ∈ B) : T p ∈ B := by
    rw [mem_grnInvariantSubalgebra_iff_forall_grnPolyAlgEquiv] at hp ⊢; intro g
    simpa [toPolynomialEndAlgHom_grnWeylAlgEquiv, grnPolyAlgEquiv_symm, hp g⁻¹] using
      LinearMap.congr_fun (congrArg (polyEnd n) (mem_grnInvariantWeylSubalgebra_iff.mp hw g)) p
  let TB : Module.End ℂ B := ⟨⟨fun b ↦ ⟨T b.1, hT_inv b.2⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
    fun _ _ ↦ Subtype.ext (map_smul T _ _)⟩
  have hlist (l : List B) : ∀ y : B, (((l.map fun b : B ↦ smulCommutator ℂ b).prod TB y) :
      polyRing n) = (l.map fun b : B ↦ smulCommutator ℂ (b : polyRing n)).prod T y.1 := by
    induction l with
    | nil => intro _; rfl
    | cons b tl ih =>
      intro y; simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
        smulCommutator_apply_apply, smul_eq_mul, Subalgebra.coe_sub, MulMemClass.coe_mul]
      exact congrArg₂ (· - ·) (ih (b * y)) (congrArg (b.1 * ·) (ih y))
  obtain ⟨m, hm⟩ := hord w; have hTB_diff : TB ∈ differentialOperators ℂ B B B m := by
    rw [mem_differentialOperators_iff_forall_list_prod] at hm ⊢; intro a
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    have hl := hlist (List.ofFn a) y; simp only [List.map_ofFn, Function.comp_def] at hl
    exact hl.trans (LinearMap.congr_fun (hm fun i ↦ (a i).1) y.1)
  let e := grnDualCoord_algEquiv n r NeZero.one_le
  let S : Module.End ℂ (polyRing n) := e.symm.toLinearMap ∘ₗ TB ∘ₗ e.toLinearMap
  have hS : S ∈ weylAlgebra ℂ (Fin n) :=
    mem_weylAlgebra_of_mem_differentialOperators (e.symm.conj_mem_differentialOperators hTB_diff)
  let w₀ := (WeylAlgebra.toPolynomialWeylAlgEquiv ℂ (Fin n)).symm ⟨S, hS⟩
  suffices heq : weylToGrnDiscLoc n r w = (cor_weyl_algEquiv n r w₀).1 from
    heq ▸ (cor_weyl_algEquiv n r w₀).2
  rw [← sub_eq_zero]; refine grnDiscWeylLoc_eq_zero_of_set_vanish (S := (B : Set (polyRing n)))
    (fun w' hw' ↦ let ⟨M, hM⟩ := hord w'; WeylAlgebra.toPolynomialEndAlgHom_injective ℂ (Fin n)
      ((poly_diffOp_eq_zero_of_grnInvariant_eq_zero (r := r) hM hw').trans (map_zero _).symm))
    fun b hb ↦ ?_
  have heval_e (Q : polyRing n) (y : Fin n → ℂ) :
      eval y (e Q).1 = eval (grnDualCoordMap n r y) Q := by
    simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun (MvPolynomial.algHom_ext
      (f := (aeval y).comp (B.val.comp e.toAlgHom)) (g := aeval (grnDualCoordMap n r y))
      fun j ↦ by simp [B, e]) Q
  let q : polyRing n := e.symm ⟨b, hb⟩
  have hcor : grnDiscLocToLocAway n r (cor_weyl_algEquiv n r w₀).1 (algebraMap _ _ (e q).1) =
      algebraMap _ _ (e (polyEnd n w₀ q)).1 :=
    weyl_intertwine ((IsScalarTower.toAlgHom ℂ (polyRing n) (locAlg n r)).comp
      (B.val.comp e.toAlgHom)) ((grnDiscLocToLocAway n r).comp
        ((weylSubalgebraGrn n r).val.comp (cor_weyl_algEquiv n r).toAlgHom)) (polyEnd n)
      (fun j a ↦ by
        change grnDiscLocToLocAway n r (cor_weyl_algEquiv n r (WeylAlgebra.X ℂ j)).1
          (algebraMap _ _ (e a).1) = algebraMap _ _ (e (polyEnd n (WeylAlgebra.X ℂ j) a)).1
        rw [coe_cor_weyl_algEquiv_X, grnDualCoordLoc_def, grnDiscLocToLocAway_ofMvPolynomialX,
          LinearMap.mulLeft_apply, ← map_mul, polyEnd, WeylAlgebra.toPolynomialEndAlgHom_X,
          MvPolynomial.weylMulX_apply, map_mul e, MulMemClass.coe_mul, coe_grnDualCoord_algEquiv_X])
      (fun d a ↦ by
        change grnDiscLocToLocAway n r (cor_weyl_algEquiv n r (WeylAlgebra.D ℂ d)).1
          (algebraMap _ _ (e a).1) = algebraMap _ _ (e (polyEnd n (WeylAlgebra.D ℂ d) a)).1
        rw [coe_cor_weyl_algEquiv_D, polyEnd, WeylAlgebra.toPolynomialEndAlgHom_D,
          MvPolynomial.weylPderiv_apply]
        refine sub_eq_zero.mp (locAway_eq_zero_of_evalAway_eq_zero fun x hx ↦ ?_)
        rw [map_sub, evalAway_grnDiscLocToLocAway_grnSymmDiffOpLoc, evalAway_algebraMap,
          show (fun z' ↦ eval z' (e a).1) = fun z' ↦ eval (grnDualCoordMap n r z') a from
            funext (heval_e a), cor_cor12_chainRule NeZero.one_le d hx
            (MvPolynomial.hasFDerivAt_eval a (grnDualCoordMap n r x)).differentiableAt
            Filter.EventuallyEq.rfl, partialDeriv_eval, heval_e, sub_self]) w₀ q
  rw [map_sub, LinearMap.sub_apply, grnDiscLocToLocAway_weylToGrnDiscLoc_algebraMap,
    show b = (e q).1 from congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩).symm, hcor,
    show polyEnd n w₀ = S from congrArg Subtype.val
      ((WeylAlgebra.toPolynomialWeylAlgEquiv ℂ (Fin n)).apply_symm_apply ⟨S, hS⟩),
    show e (S q) = TB (e q) from e.apply_symm_apply (TB (e q))]
  exact sub_self (algebraMap _ _ (TB (e q)).1)
/-- Double inclusion chain: $W_n^{G(r, n)} \subseteq \mathcal{W}_n \subseteq
((W_n)_{\mathrm{disc}_{G(r, n)}})^{G(r, n)}$. -/
theorem remark_14_weyl_inclusions (n r : ℕ) [NeZero r] :
    Subalgebra.map (weylToGrnDiscLoc n r) (grnInvariantWeylSubalgebra n r) ≤ weylSubalgebraGrn n r ∧
      weylSubalgebraGrn n r ≤ grnInvariantLocWeylSubalgebra n r :=
  ⟨map_grnInvariantWeylSubalgebra_le_weylSubalgebraGrn n r,
    weylSubalgebraGrn_le_grnInvariantLocWeylSubalgebra n r⟩
/-- For $1 \le n$ and $(2 \le r \vee 2 \le n)$, $\mathcal{D}_n^{\mathrm{loc}} \notin W_n$. -/
theorem grnSymmDiffOpLoc_last_notMem_range_weylToGrnDiscLoc {n r : ℕ} [NeZero r] (hn : 1 ≤ n)
    (hrn : 2 ≤ r ∨ 2 ≤ n) :
    grnSymmDiffOpLoc n r ⟨n - 1, by omega⟩ ∉ (weylToGrnDiscLoc n r).range := by
  rintro ⟨w, hw⟩; change weylToGrnDiscLoc n r w = _ at hw; let i₀ : Fin n := ⟨0, hn⟩
  let P : polyRing n := ∏ j ∈ Finset.univ.erase i₀, (X j ^ r - X i₀ ^ r)
  let X₀ : polyRing n := X i₀; let Q : polyRing n := C (r : ℂ) * X i₀ ^ (r - 1) * P
  have hqQ : polyEnd n w X₀ * Q = C (n.factorial : ℂ) :=
    mvPolynomial_eq_of_eval_distinctPowDomain (NeZero.one_le (n := r)) fun x hx ↦ by
      have hev := congrArg (fun z ↦ evalAway hx (grnDiscLocToLocAway n r z (algebraMap _ _ X₀))) hw
      rw [grnDiscLocToLocAway_weylToGrnDiscLoc_algebraMap, evalAway_algebraMap,
        evalAway_grnDiscLocToLocAway_grnSymmDiffOpLoc] at hev
      have hpderiv (i) : partialDeriv i (fun z ↦ eval z X₀) x = if i = i₀ then 1 else 0 := by
        rw [partialDeriv_eval]; rcases eq_or_ne i i₀ with rfl | hne <;>
          [simp [X₀]; simp [X₀, MvPolynomial.pderiv_X_of_ne hne.symm, hne]]
      have hfilt : (Finset.univ.powersetCard n).filter (i₀ ∈ ·) = {Finset.univ} := by
        ext I; simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, Finset.mem_singleton]
        exact ⟨fun h ↦ Finset.eq_univ_of_card I (by simpa using h.1), fun h ↦ by simp [h]⟩
      have hne_d : (r : ℂ) * x i₀ ^ (r - 1) * eval x P ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne r))
          (pow_ne_zero _ ((mem_distinctPowDomain_iff.mp hx).1 i₀))) <| by
          simp only [P, map_prod, map_sub, map_pow, MvPolynomial.eval_X]
          exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
            sub_ne_zero.mpr ((mem_distinctPowDomain_iff.mp hx).2 j i₀ (Finset.ne_of_mem_erase hj))
      rw [map_mul, MvPolynomial.eval_C, hev, show n - 1 + 1 = n by omega,
        grnSymmDiffOp_eq_sum_vectorField]
      simp_rw [hpderiv, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq' Finset.univ i₀]
      simp only [Q, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mem_univ,
        ↓reduceIte, grnVectorFieldCoeff_def, hfilt, Finset.sum_singleton]
      rw [show (∏ j ∈ Finset.univ.erase i₀, (x j ^ r - x i₀ ^ r)) =
          eval x P by simp [P], mul_assoc, inv_mul_cancel₀ hne_d, mul_one]
  have hev0 := congrArg (eval 0) hqQ; have hQ0 : eval 0 Q = 0 := by
    rcases hrn with hr2 | hn2; · simp [Q, zero_pow (by omega : r - 1 ≠ 0)]
    have hP0 : eval 0 P = 0 := by
      simp only [P, map_prod, map_sub, map_pow, MvPolynomial.eval_X, Pi.zero_apply]
      exact Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨by simp [i₀], Finset.mem_univ (⟨1, hn2⟩ : Fin n)⟩) (sub_self _)
    rw [show Q = C (r : ℂ) * X i₀ ^ (r - 1) * P from rfl, map_mul, hP0, mul_zero]
  rw [map_mul, hQ0, mul_zero, MvPolynomial.eval_C] at hev0
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hev0.symm
/-- Generator non-polynomiality: $\exists d$, $\mathcal{D}_d^{\mathrm{loc}} \notin W_n$. -/
theorem exists_grnSymmDiffOpLoc_notMem_range_weylToGrnDiscLoc {n r : ℕ} [NeZero r] (hn : 1 ≤ n)
    (hrn : 2 ≤ r ∨ 2 ≤ n) : ∃ d, grnSymmDiffOpLoc n r d ∉ (weylToGrnDiscLoc n r).range :=
  ⟨⟨n - 1, by omega⟩, grnSymmDiffOpLoc_last_notMem_range_weylToGrnDiscLoc hn hrn⟩
/-- Strict left inclusion $W_n^{G(r, n)} \subsetneq \mathcal{W}_n$ for $1 \le n$ and
$(2 \le r \vee 2 \le n)$. -/
theorem remark_14_strict_inclusion {n r : ℕ} [NeZero r] (hn : 1 ≤ n) (hrn : 2 ≤ r ∨ 2 ≤ n) :
    Subalgebra.map (weylToGrnDiscLoc n r) (grnInvariantWeylSubalgebra n r) <
      weylSubalgebraGrn n r :=
  lt_of_le_of_ne (map_grnInvariantWeylSubalgebra_le_weylSubalgebraGrn n r) fun heq ↦
    grnSymmDiffOpLoc_last_notMem_range_weylToGrnDiscLoc hn hrn <|
      let ⟨w, _, hw⟩ := heq.symm ▸ grnSymmDiffOpLoc_mem_weylSubalgebraGrn n r ⟨n - 1, by omega⟩
      ⟨w, hw⟩
private lemma eq_top_of_discGrn_eq_one_and_subsingleton_group {n r : ℕ} [NeZero r]
    (hdisc : discGrn n r ℂ = 1) (hsub : Subsingleton (grnGroup n r)) :
    Subalgebra.map (weylToGrnDiscLoc n r) (grnInvariantWeylSubalgebra n r) = ⊤ := by
  rw [eq_top_iff]; intro z _; induction z using OreLocalization.ind with | _ w s =>
  obtain ⟨m, hm⟩ := mem_discPowSubmonoid_iff.mp s.2; have hmul := mul_oreDiv_eq w s
  rw [show s.1 = 1 by rw [← hm, hdisc, map_one, one_pow], map_one, one_mul] at hmul
  exact hmul ▸ ⟨w, fun g ↦ by rw [Subsingleton.elim g 1, grnWeylAlgEquiv_one]; rfl, rfl⟩
/-- At $(n, r) = (1, 1)$, both inclusions of the Weyl subalgebra chain collapse to equalities. -/
theorem remark_14_eq_of_one_one :
    Subalgebra.map (weylToGrnDiscLoc 1 1) (grnInvariantWeylSubalgebra 1 1) = weylSubalgebraGrn 1 1 ∧
      weylSubalgebraGrn 1 1 = grnInvariantLocWeylSubalgebra 1 1 := by
  have hdisc : discGrn 1 1 ℂ = 1 := (discGrn_one 1 ℂ).trans <| Finset.prod_eq_one fun p hp ↦
    (lt_irrefl p.1 ((Subsingleton.elim p.1 p.2) ▸ (Finset.mem_filter.mp hp).2)).elim
  have hg1 (g : grnGroup 1 1) : g = 1 := Subtype.ext <| by
    rcases mem_grnGroup_iff.mp g.2 with ⟨u, σ, hg⟩; rw [← hg]; ext v i
    simp [Subsingleton.elim σ 1, show (u i : ℂˣ) = 1 by
      simpa using (mem_rootsOfUnity 1 (u i : ℂˣ)).mp (u i).2]
  have htop := eq_top_of_discGrn_eq_one_and_subsingleton_group hdisc
    ⟨fun a b ↦ (hg1 a).trans (hg1 b).symm⟩
  have ⟨hle1, hle2⟩ := remark_14_weyl_inclusions 1 1
  have hw_top : weylSubalgebraGrn 1 1 = ⊤ := eq_top_iff.mpr (htop ▸ hle1)
  exact ⟨htop.trans hw_top.symm, hw_top.trans (eq_top_iff.mpr (hw_top ▸ hle2)).symm⟩
/-- Sharp boundary for $W_n^{G(r, n)} \subsetneq \mathcal{W}_n$ ($r \ge 1$). -/
theorem remark_14_strict_inclusion_iff (n r : ℕ) [NeZero r] :
    Subalgebra.map (weylToGrnDiscLoc n r) (grnInvariantWeylSubalgebra n r) <
        weylSubalgebraGrn n r ↔ 1 ≤ n ∧ (2 ≤ r ∨ 2 ≤ n) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hn, hrn⟩ ↦ remark_14_strict_inclusion hn hrn⟩
  have hr : 1 ≤ r := NeZero.one_le; by_contra hnot; rcases eq_or_ne n 0 with rfl | hn0
  · exact not_top_lt (eq_top_of_discGrn_eq_one_and_subsingleton_group (n := 0) (r := r)
      (by simp [discGrn_def]) ⟨fun _ _ ↦ Subtype.ext <| by ext _ i; exact Fin.elim0 i⟩ ▸ hlt)
  · obtain ⟨rfl, rfl⟩ : n = 1 ∧ r = 1 := (by omega); exact hlt.ne remark_14_eq_of_one_one.1
end Papers.arxiv_2608_18139
end
