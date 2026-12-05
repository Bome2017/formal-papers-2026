module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Cimprič, "Semiprime and real
   submodules of arbitrary modules are intersections of prime and real prime submodules",
   arXiv:2610.15869v1, https://arxiv.org/abs/2610.15869v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Papers.arxiv_2610_15869.SemiprimeDecomposition

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Section 3 Examples: Product and Infinite-Rank Free Module Decompositions

Formalizes `\label{ex:decomp}` (lines 219–221) and `\label{ex:freeinf}` (lines 223–229) of
Jakob Cimprič, *Semiprime and real submodules of arbitrary modules are intersections of prime and
real prime submodules* (`arXiv:2610.15869`), over $R = k[x, y]$ (`MvPolynomial (Fin 2) k`) with
ideals $(x) = (X_0)$, $(y) = (X_1)$, and $\mathfrak{m} = (x, y) = (X_0, X_1)$.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule

private lemma qsmul_eq {R : Type*} [CommRing R] (I : Ideal R) (r : R) (x : R ⧸ I) :
    r • x = Ideal.Quotient.mk I r * x := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- For any prime ideal $\mathfrak{p}$ of $R$, $R / \mathfrak{p}$ is a prime $R$-module. -/
theorem isPrimeModule_quotient_of_isPrime {R : Type*} [CommRing R] (p : Ideal R) [hp : p.IsPrime] :
    IsPrimeModule R (R ⧸ p) := by
  rw [← isPrime_iff_quotient, Submodule.isPrime_iff]
  exact ⟨hp.ne_top, fun {r _} hrm ↦ by
    simpa [smul_eq_mul, Ideal.smul_top_eq_map, Set.mem_singleton_iff] using
      (hp.mem_or_mem hrm).symm⟩

/-! ### 1. Ideals and quotients of `k[x, y]` -/

variable (k : Type*) [Field k]
local notation "R₂" => MvPolynomial (Fin 2) k

/-- The principal ideal $(x) = (X_0)$ in $k[x, y]$. -/
noncomputable def idealX : Ideal R₂ := Ideal.span {MvPolynomial.X 0}

/-- Definitional unfolding of `idealX`. -/
theorem idealX_def : idealX k = Ideal.span {MvPolynomial.X (0 : Fin 2)} := by rfl

/-- Membership in `idealX k` is divisibility by $X_0$. -/
theorem mem_idealX_iff {f : R₂} : f ∈ idealX k ↔ MvPolynomial.X 0 ∣ f := by
  rw [idealX_def, Ideal.mem_span_singleton]

/-- The principal ideal $(y) = (X_1)$ in $k[x, y]$. -/
noncomputable def idealY : Ideal R₂ := Ideal.span {MvPolynomial.X 1}

/-- Definitional unfolding of `idealY`. -/
theorem idealY_def : idealY k = Ideal.span {MvPolynomial.X (1 : Fin 2)} := by rfl

/-- Membership in `idealY k` is divisibility by $X_1$. -/
theorem mem_idealY_iff {f : R₂} : f ∈ idealY k ↔ MvPolynomial.X 1 ∣ f := by
  rw [idealY_def, Ideal.mem_span_singleton]

/-- The maximal ideal $\mathfrak{m} = (x, y) = (X_0, X_1)$ in $k[x, y]$. -/
noncomputable def maxIdealXY : Ideal R₂ := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Definitional unfolding of `maxIdealXY`. -/
theorem maxIdealXY_def :
    maxIdealXY k = Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by rfl

private noncomputable def evalAtZeroY : R₂ →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![0, Polynomial.X]
private noncomputable def evalAtXZero : R₂ →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, 0]
private noncomputable def evalAtOrigin : R₂ →ₐ[k] k := MvPolynomial.aeval (0 : Fin 2 → k)
private noncomputable def swapXY : R₂ ≃ₐ[k] R₂ := MvPolynomial.renameEquiv k (Equiv.swap 0 1)

private lemma ker_evalAtZeroY : RingHom.ker (evalAtZeroY k) = idealX k := by
  ext f; rw [RingHom.mem_ker, mem_idealX_iff]
  have h : evalAtZeroY k = (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toAlgHom.comp
      (((Polynomial.aeval (0 : MvPolynomial (Fin 1) k)).restrictScalars k).comp
        (MvPolynomial.finSuccEquiv k 1).toAlgHom) := MvPolynomial.algHom_ext <| Fin.cases
    (by simp [evalAtZeroY, MvPolynomial.finSuccEquiv_X_zero])
    (fun j ↦ by dsimp; rw [MvPolynomial.finSuccEquiv_X_succ, Fin.eq_zero j]; simp [evalAtZeroY])
  refine ⟨fun hf ↦ ?_, fun ⟨q, hq⟩ ↦ by simp [hq, evalAtZeroY]⟩
  have hcoeff : (MvPolynomial.finSuccEquiv k 1 f).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_aeval_zero]
    exact (MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective (by simpa [h] using hf)
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hcoeff
  exact ⟨(MvPolynomial.finSuccEquiv k 1).symm q, (MvPolynomial.finSuccEquiv k 1).injective
    (by simpa [map_mul, MvPolynomial.finSuccEquiv_X_zero] using hq)⟩

private lemma surjective_evalAtZeroY : Function.Surjective (evalAtZeroY k) := fun p ↦
  ⟨Polynomial.aeval (MvPolynomial.X 1) p, AlgHom.congr_fun
    (Polynomial.algHom_ext (by simp [evalAtZeroY]) :
      (evalAtZeroY k).comp (Polynomial.aeval (MvPolynomial.X 1)) = AlgHom.id k _) p⟩

private lemma evalAtXZero_eq_swapXY (f : R₂) : evalAtXZero k f = evalAtZeroY k (swapXY k f) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (fun i ↦ by
    fin_cases i <;> simp [evalAtXZero, evalAtZeroY, swapXY]) :
    evalAtXZero k = (evalAtZeroY k).comp (swapXY k).toAlgHom) f

private lemma ker_evalAtXZero : RingHom.ker (evalAtXZero k) = idealY k := by
  ext f; rw [RingHom.mem_ker, evalAtXZero_eq_swapXY, mem_idealY_iff,
    ← RingHom.mem_ker, ker_evalAtZeroY, mem_idealX_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(swapXY k).symm q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨swapXY k q, by simp [hq, swapXY]⟩⟩
  have hq' := congrArg (swapXY k).symm hq
  rw [AlgEquiv.symm_apply_apply, map_mul] at hq'; simpa [swapXY] using hq'

private lemma surjective_evalAtXZero : Function.Surjective (evalAtXZero k) := fun p ↦
  let ⟨f, hf⟩ := surjective_evalAtZeroY k p
  ⟨(swapXY k).symm f, by rw [evalAtXZero_eq_swapXY, AlgEquiv.apply_symm_apply, hf]⟩

/-- Membership in `maxIdealXY k` is vanishing at $(0, 0)$. -/
theorem mem_maxIdealXY_iff {f : R₂} : f ∈ maxIdealXY k ↔ MvPolynomial.eval 0 f = 0 := by
  rw [maxIdealXY_def]
  refine ⟨fun hf ↦ Submodule.span_induction (fun _ hx ↦ by rcases hx with rfl | rfl <;> simp)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf, fun hf ↦ ?_⟩
  rw [f.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hm_ne : m ≠ 0 := by
    rintro rfl; rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hf
    exact (MvPolynomial.mem_support_iff.mp hm) hf
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm_ne
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hmul : MvPolynomial.monomial m (f.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (f.coeff m) * MvPolynomial.X i := by
    rw [show (MvPolynomial.X i : R₂) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one, hm']
  exact hmul ▸ Ideal.mul_mem_left _ _ (by fin_cases i <;> exact Ideal.subset_span (by simp))

private lemma ker_evalAtOrigin : RingHom.ker (evalAtOrigin k) = maxIdealXY k := by
  ext f; rw [RingHom.mem_ker, mem_maxIdealXY_iff]; rfl

private lemma surjective_evalAtOrigin : Function.Surjective (evalAtOrigin k) :=
  fun c ↦ ⟨MvPolynomial.C c, by simp [evalAtOrigin]⟩

/-- The $k$-algebra isomorphism $k[x, y] / (x) \simeq_k k[y]$. -/
noncomputable def quotIdealXAlgEquiv : (R₂ ⧸ idealX k) ≃ₐ[k] Polynomial k :=
  (Ideal.quotientEquivAlgOfEq k (ker_evalAtZeroY k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalAtZeroY k))

/-- Evaluation formula for `quotIdealXAlgEquiv`. -/
@[simp] theorem quotIdealXAlgEquiv_mk (f : R₂) :
    quotIdealXAlgEquiv k (Ideal.Quotient.mk (idealX k) f) =
      MvPolynomial.aeval ![0, Polynomial.X] f := by simp [quotIdealXAlgEquiv]; rfl

/-- The $k$-algebra isomorphism $k[x, y] / (y) \simeq_k k[x]$. -/
noncomputable def quotIdealYAlgEquiv : (R₂ ⧸ idealY k) ≃ₐ[k] Polynomial k :=
  (Ideal.quotientEquivAlgOfEq k (ker_evalAtXZero k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalAtXZero k))

/-- Evaluation formula for `quotIdealYAlgEquiv`. -/
@[simp] theorem quotIdealYAlgEquiv_mk (f : R₂) :
    quotIdealYAlgEquiv k (Ideal.Quotient.mk (idealY k) f) =
      MvPolynomial.aeval ![Polynomial.X, 0] f := by simp [quotIdealYAlgEquiv]; rfl

/-- The $k$-algebra isomorphism $k[x, y] / (x, y) \simeq_k k$. -/
noncomputable def quotMaxIdealXYAlgEquiv : (R₂ ⧸ maxIdealXY k) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (ker_evalAtOrigin k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalAtOrigin k))

/-- Evaluation formula for `quotMaxIdealXYAlgEquiv`. -/
@[simp] theorem quotMaxIdealXYAlgEquiv_mk (f : R₂) :
    quotMaxIdealXYAlgEquiv k (Ideal.Quotient.mk (maxIdealXY k) f) = MvPolynomial.eval 0 f := by
  rw [quotMaxIdealXYAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]; rfl

/-- Inverse evaluation formula for `quotMaxIdealXYAlgEquiv`. -/
@[simp] theorem quotMaxIdealXYAlgEquiv_symm_apply (c : k) :
    (quotMaxIdealXYAlgEquiv k).symm c = Ideal.Quotient.mk (maxIdealXY k) (MvPolynomial.C c) :=
  (quotMaxIdealXYAlgEquiv k).injective (by simp)

/-- The ideal $(x)$ is prime in $k[x, y]$. -/
theorem isPrime_idealX : (idealX k).IsPrime := ker_evalAtZeroY k ▸ RingHom.ker_isPrime _

/-- The ideal $(y)$ is prime in $k[x, y]$. -/
theorem isPrime_idealY : (idealY k).IsPrime := ker_evalAtXZero k ▸ RingHom.ker_isPrime _

/-- The quotient $k[x, y] / (x)$ is an integral domain. -/
theorem isDomain_quotient_idealX : IsDomain (R₂ ⧸ idealX k) :=
  let _ := isPrime_idealX k; Ideal.Quotient.isDomain (idealX k)

/-- The quotient $k[x, y] / (y)$ is an integral domain. -/
theorem isDomain_quotient_idealY : IsDomain (R₂ ⧸ idealY k) :=
  let _ := isPrime_idealY k; Ideal.Quotient.isDomain (idealY k)

/-- The ideal $\mathfrak{m} = (x, y)$ is maximal in $k[x, y]$. -/
theorem isMaximal_maxIdealXY : (maxIdealXY k).IsMaximal :=
  ker_evalAtOrigin k ▸ RingHom.ker_isMaximal_of_surjective _ (surjective_evalAtOrigin k)

/-- The ideal $\mathfrak{m} = (x, y)$ is prime in $k[x, y]$. -/
theorem isPrime_maxIdealXY : (maxIdealXY k).IsPrime := (isMaximal_maxIdealXY k).isPrime

local instance instIsPrimeIdealX : (idealX k).IsPrime := isPrime_idealX k
local instance instIsPrimeIdealY : (idealY k).IsPrime := isPrime_idealY k
local instance instIsPrimeMaxIdealXY : (maxIdealXY k).IsPrime := isPrime_maxIdealXY k
local instance instIsDomainQuotIdealX : IsDomain (R₂ ⧸ idealX k) := isDomain_quotient_idealX k
local instance instIsDomainQuotIdealY : IsDomain (R₂ ⧸ idealY k) := isDomain_quotient_idealY k

/-- We have $(x) \le (x, y)$ in $k[x, y]$. -/
theorem idealX_le_maxIdealXY : idealX k ≤ maxIdealXY k := by
  rw [idealX_def, maxIdealXY_def]; exact Ideal.span_mono (by simp)

/-- The variable $y = X_1$ does not lie in $(x)$. -/
theorem X_one_notMem_idealX : MvPolynomial.X (1 : Fin 2) ∉ idealX k := fun h ↦ by
  have h1 := congrArg (quotIdealXAlgEquiv k) (Ideal.Quotient.eq_zero_iff_mem.mpr h); simp at h1

/-- The variable $x = X_0$ does not lie in $(y)$. -/
theorem X_zero_notMem_idealY : MvPolynomial.X (0 : Fin 2) ∉ idealY k := fun h ↦ by
  have h1 := congrArg (quotIdealYAlgEquiv k) (Ideal.Quotient.eq_zero_iff_mem.mpr h); simp at h1

/-- The ideal $(x)$ is nonzero in $k[x, y]$. -/
theorem idealX_ne_bot : idealX k ≠ ⊥ := fun h ↦
  MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp (h ▸ (mem_idealX_iff k).mpr dvd_rfl))

/-- Strict inclusion $(x) < (x, y)$ in $k[x, y]$. -/
theorem idealX_lt_maxIdealXY : idealX k < maxIdealXY k :=
  lt_of_le_of_ne (idealX_le_maxIdealXY k) fun heq ↦
    X_one_notMem_idealX k (heq ▸ (mem_maxIdealXY_iff k).mpr (by simp))

/-- In $k[x, y]$, $(x) \cap (y) = (x y)$. -/
theorem idealX_inf_idealY :
    idealX k ⊓ idealY k = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := by
  refine le_antisymm (fun f ⟨hfX, hfY⟩ ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
    ⟨(mem_idealX_iff k).mpr ⟨_, rfl⟩, (mem_idealY_iff k).mpr ⟨_, mul_comm _ _⟩⟩)
  obtain ⟨g, rfl⟩ := (mem_idealX_iff k).mp hfX
  have hev : Polynomial.X * evalAtXZero k g = 0 := by
    simpa [map_mul, evalAtXZero] using
      congrArg (quotIdealYAlgEquiv k) (Ideal.Quotient.eq_zero_iff_mem.mpr hfY)
  obtain ⟨q, rfl⟩ := (mem_idealY_iff k).mp <| by
    rw [← ker_evalAtXZero k, RingHom.mem_ker]
    exact (mul_eq_zero.mp hev).resolve_left Polynomial.X_ne_zero
  exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩

/-- $k[x, y] / (x)$ is a prime $k[x, y]$-module. -/
theorem isPrimeModule_quotient_idealX : IsPrimeModule R₂ (R₂ ⧸ idealX k) :=
  isPrimeModule_quotient_of_isPrime (idealX k)

/-- $k[x, y] / (y)$ is a prime $k[x, y]$-module. -/
theorem isPrimeModule_quotient_idealY : IsPrimeModule R₂ (R₂ ⧸ idealY k) :=
  isPrimeModule_quotient_of_isPrime (idealY k)

/-- $k[x, y] / (x, y)$ is a prime $k[x, y]$-module. -/
theorem isPrimeModule_quotient_maxIdealXY : IsPrimeModule R₂ (R₂ ⧸ maxIdealXY k) :=
  isPrimeModule_quotient_of_isPrime (maxIdealXY k)

/-! ### 2. Example `ex:decomp`: $M = R / (x) \oplus R / (y)$ -/

section ExampleDecomp

local notation "M₂" => (R₂ ⧸ idealX k) × (R₂ ⧸ idealY k)

/-- In Example `ex:decomp`, $M = R / (x) \oplus R / (y)$ is a colon-semiprime $R$-module. -/
theorem isColonSemiprimeModule_quotient_idealX_prod_quotient_idealY :
    IsColonSemiprimeModule R₂ M₂ :=
  IsColonSemiprimeModule.prod (isPrimeModule_quotient_idealX k).isColonSemiprimeModule
    (isPrimeModule_quotient_idealY k).isColonSemiprimeModule

/-- In $M = R / (x) \oplus R / (y)$, the annihilator of $(\bar{1}, 0)$ is $(x)$. -/
theorem bot_colon_one_zero_quotient_idealX_prod_quotient_idealY :
    (⊥ : Submodule R₂ M₂).colon {(1, 0)} = idealX k := by
  ext r; simp [mem_colon_singleton, qsmul_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- The annihilator of $M = R / (x) \oplus R / (y)$ is $(x) \cap (y) = (x y)$. -/
theorem annihilator_quotient_idealX_prod_quotient_idealY :
    Module.annihilator R₂ M₂ = idealX k ⊓ idealY k := by
  ext r; rw [Module.mem_annihilator, Ideal.mem_inf]
  refine ⟨fun hr ↦
      ⟨by simpa [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem] using congrArg Prod.fst (hr (1, 0)),
       by simpa [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem] using congrArg Prod.snd (hr (0, 1))⟩,
    fun ⟨hrX, hrY⟩ ⟨u, v⟩ ↦ Prod.ext
      (by simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hrX])
      (by simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hrY])⟩

/-- $M = R / (x) \oplus R / (y)$ is not a prime $R$-module. -/
theorem not_isPrimeModule_quotient_idealX_prod_quotient_idealY : ¬ IsPrimeModule R₂ M₂ := by
  intro hprime
  have heq := hprime.bot_colon_singleton_eq_annihilator
    (show ((1, 0) : M₂) ≠ 0 from fun h ↦ one_ne_zero (congrArg Prod.fst h))
  rw [bot_colon_one_zero_quotient_idealX_prod_quotient_idealY,
    annihilator_quotient_idealX_prod_quotient_idealY] at heq
  exact X_zero_notMem_idealY k ((heq ▸ (mem_idealX_iff k).mpr dvd_rfl).2)

/-- Coordinate characterization of $(x) \cdot M$ in $M = R / (x) \oplus R / (y)$. -/
theorem mem_idealX_smul_top_decomp_iff {m : M₂} :
    m ∈ idealX k • (⊤ : Submodule R₂ M₂) ↔
      m.1 = 0 ∧ ∃ r ∈ maxIdealXY k, Ideal.Quotient.mk (idealY k) r = m.2 := by
  refine ⟨fun hm ↦ ?_, fun ⟨hm1, r, hr, hrm2⟩ ↦ ?_⟩
  · refine smul_induction_on hm (fun r hr ⟨u, v⟩ _ ↦ ?_)
      fun _ _ ⟨h11, r₁, hr₁, hrm₁⟩ ⟨h21, r₂, hr₂, hrm₂⟩ ↦
        ⟨by simp [h11, h21], r₁ + r₂, (maxIdealXY k).add_mem hr₁ hr₂, by simp [hrm₁, hrm₂]⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨by simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr],
      r * b, (maxIdealXY k).mul_mem_right b (idealX_le_maxIdealXY k hr), by simp [qsmul_eq]⟩
  · rw [maxIdealXY_def, Ideal.mem_span_pair] at hr; obtain ⟨a, b, rfl⟩ := hr
    have hb : Ideal.Quotient.mk (idealY k) (b * MvPolynomial.X 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_idealY_iff k).mpr ⟨b, mul_comm _ _⟩)
    have hsmul : (MvPolynomial.X 0 : R₂) •
        ((0 : R₂ ⧸ idealX k), Ideal.Quotient.mk (idealY k) a) = m :=
      Prod.ext (by simpa using hm1.symm) (by rw [← hrm2]; simp [qsmul_eq, hb, mul_comm])
    exact hsmul ▸ smul_mem_smul ((mem_idealX_iff k).mpr dvd_rfl) mem_top

/-- Submodule equality $(x) \cdot M = 0 \oplus (x, y) / (y)$ for $M = R / (x) \oplus R / (y)$. -/
theorem idealX_smul_top_decomp_eq_prod :
    idealX k • (⊤ : Submodule R₂ M₂) = (⊥ : Submodule R₂ (R₂ ⧸ idealX k)).prod
      (Submodule.map (Ideal.Quotient.mkₐ R₂ (idealY k)).toLinearMap (maxIdealXY k)) := by
  ext ⟨u, v⟩; rw [mem_idealX_smul_top_decomp_iff]; simp [Ideal.Quotient.mkₐ_eq_mk]

/-- In $M = R / (x) \oplus R / (y)$, $K(0, (x)) = 0 \oplus R / (y) = \ker \mathrm{fst}$. -/
theorem primeComponent_bot_idealX :
    primeComponent (⊥ : Submodule R₂ M₂) (idealX k) =
      LinearMap.ker (LinearMap.fst R₂ (R₂ ⧸ idealX k) (R₂ ⧸ idealY k)) := by
  ext ⟨u, v⟩; rw [mem_primeComponent_iff, bot_sup_eq, LinearMap.mem_ker, LinearMap.fst_apply]
  refine ⟨fun ⟨s, hs, hsm⟩ ↦ ?_, fun hu ↦ ⟨MvPolynomial.X 1, X_one_notMem_idealX k, ?_⟩⟩
  · have h1 := ((mem_idealX_smul_top_decomp_iff k).mp hsm).1
    exact (mul_eq_zero.mp (show Ideal.Quotient.mk (idealX k) s * u = 0 from h1)).resolve_left
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hs)
  · subst hu; rw [show (MvPolynomial.X 1 : R₂) • ((0, v) : M₂) = 0 from Prod.ext (by simp)
      (by simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_idealY_iff k).mpr dvd_rfl)])]
    exact zero_mem _

/-- In $M = R / (x) \oplus R / (y)$, $K(0, (y)) = R / (x) \oplus 0 = \ker \mathrm{snd}$. -/
theorem primeComponent_bot_idealY :
    primeComponent (⊥ : Submodule R₂ M₂) (idealY k) =
      LinearMap.ker (LinearMap.snd R₂ (R₂ ⧸ idealX k) (R₂ ⧸ idealY k)) := by
  ext ⟨u, v⟩; rw [mem_primeComponent_iff, bot_sup_eq, LinearMap.mem_ker, LinearMap.snd_apply]
  refine ⟨fun ⟨s, hs, hsm⟩ ↦ ?_, fun hv ↦ ⟨MvPolynomial.X 0, X_zero_notMem_idealY k, ?_⟩⟩
  · have h2 : (s • (u, v)).2 = 0 := smul_induction_on hsm (fun r hr ⟨_, _⟩ _ ↦ by
        simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    exact (mul_eq_zero.mp (show Ideal.Quotient.mk (idealY k) s * v = 0 from h2)).resolve_left
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hs)
  · subst hv; rw [show (MvPolynomial.X 0 : R₂) • ((u, 0) : M₂) = 0 from Prod.ext
      (by simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_idealX_iff k).mpr dvd_rfl)])
      (by simp)]
    exact zero_mem _

/-- $K(0, (x)) = 0 \oplus R / (y)$ is a prime submodule of $M = R / (x) \oplus R / (y)$. -/
theorem isPrime_primeComponent_bot_idealX :
    (primeComponent (⊥ : Submodule R₂ M₂) (idealX k)).IsPrime :=
  isPrime_primeComponent_of_ne_top fun htop ↦ by
    have h10 : ((1, 0) : M₂) ∈ _ := htop.symm ▸ mem_top; simp [primeComponent_bot_idealX] at h10

/-- $K(0, (y)) = R / (x) \oplus 0$ is a prime submodule of $M = R / (x) \oplus R / (y)$. -/
theorem isPrime_primeComponent_bot_idealY :
    (primeComponent (⊥ : Submodule R₂ M₂) (idealY k)).IsPrime :=
  isPrime_primeComponent_of_ne_top fun htop ↦ by
    have h01 : ((0, 1) : M₂) ∈ _ := htop.symm ▸ mem_top; simp [primeComponent_bot_idealY] at h01

/-- In Example `ex:decomp`, $0 = K(0, (x)) \cap K(0, (y))$ is a prime decomposition. -/
theorem bot_eq_primeComponent_idealX_inf_idealY :
    (⊥ : Submodule R₂ M₂) = primeComponent ⊥ (idealX k) ⊓ primeComponent ⊥ (idealY k) := by
  rw [primeComponent_bot_idealX, primeComponent_bot_idealY]; ext ⟨u, v⟩; simp [Prod.ext_iff]

end ExampleDecomp

/-! ### 3. Example `ex:freeinf`: a submodule of `ℕ →₀ k[x, y]` -/

section ExampleFreeInf

local notation "V₂" => {n : ℕ // 1 ≤ n} →₀ (R₂ ⧸ maxIdealXY k)

/-- The submodule $N = \{f \in R^{(\mathbb{N})} : \sum_n f_n \in (x) \text{ and }
\forall n,\, f_n \in \mathfrak{m}\}$ of Example `ex:freeinf`. -/
noncomputable def freeInfSubmodule : Submodule R₂ (ℕ →₀ R₂) where
  carrier := {f | f.sum (fun _ r ↦ r) ∈ idealX k ∧ ∀ n : ℕ, f n ∈ maxIdealXY k}
  zero_mem' := by simp
  add_mem' {f g} hf hg :=
    ⟨by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact (idealX k).add_mem hf.1 hg.1,
      fun n ↦ (maxIdealXY k).add_mem (hf.2 n) (hg.2 n)⟩
  smul_mem' c {f} hf :=
    ⟨by rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        simpa [← Finsupp.mul_sum] using (idealX k).mul_mem_left c hf.1,
      fun n ↦ (maxIdealXY k).mul_mem_left c (hf.2 n)⟩

/-- Definitional unfolding of `freeInfSubmodule`. -/
theorem freeInfSubmodule_def : (freeInfSubmodule k : Set (ℕ →₀ R₂)) =
    {f | f.sum (fun _ r ↦ r) ∈ idealX k ∧ ∀ n : ℕ, f n ∈ maxIdealXY k} := by ext f; rfl

/-- Membership characterization for `freeInfSubmodule`. -/
@[simp] theorem mem_freeInfSubmodule_iff {f : ℕ →₀ R₂} :
    f ∈ freeInfSubmodule k ↔ f.sum (fun _ r ↦ r) ∈ idealX k ∧ ∀ n : ℕ, f n ∈ maxIdealXY k :=
  Iff.rfl

/-- Conditions $\sum_n f_n \in (x)$ and $f_n \in \mathfrak{m}$ ($n \ge 1$) force
$f_0 \in \mathfrak{m}$. -/
theorem apply_zero_mem_maxIdealXY_of_sum_mem {f : ℕ →₀ R₂}
    (hsum : f.sum (fun _ r ↦ r) ∈ idealX k) (hpos : ∀ n : ℕ, 1 ≤ n → f n ∈ maxIdealXY k) :
    f 0 ∈ maxIdealXY k := by
  by_cases h0 : (0 : ℕ) ∈ f.support
  · have heq := eq_sub_of_add_eq (Finset.add_sum_erase f.support (fun n ↦ f n) h0)
    exact heq ▸ (maxIdealXY k).sub_mem (idealX_le_maxIdealXY k hsum) ((maxIdealXY k).sum_mem
      fun n hn ↦ hpos n (Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1))
  · exact (Finsupp.notMem_support_iff.mp h0) ▸ (maxIdealXY k).zero_mem

/-- Every $f \in N$ satisfies $f_0 \in \mathfrak{m}$. -/
theorem apply_zero_mem_maxIdealXY_of_mem_freeInfSubmodule {f : ℕ →₀ R₂}
    (hf : f ∈ freeInfSubmodule k) : f 0 ∈ maxIdealXY k := ((mem_freeInfSubmodule_iff k).mp hf).2 0

/-- The quotient map
$\varphi : R^{(\mathbb{N})} \to (R / (x)) \times (R / \mathfrak{m})^{(\mathbb{N}_{\ge 1})}$. -/
noncomputable def freeInfQuotMap : (ℕ →₀ R₂) →ₗ[R₂] (R₂ ⧸ idealX k) × V₂ :=
  LinearMap.prod
    ((Ideal.Quotient.mkₐ R₂ (idealX k)).toLinearMap.comp
      (Finsupp.linearCombination R₂ (fun _ : ℕ ↦ (1 : R₂))))
    ((Finsupp.mapRange.linearMap (Ideal.Quotient.mkₐ R₂ (maxIdealXY k)).toLinearMap).comp
      (Finsupp.lcomapDomain (Subtype.val : {n : ℕ // 1 ≤ n} → ℕ) Subtype.val_injective))

/-- First coordinate formula for `freeInfQuotMap`. -/
@[simp] theorem freeInfQuotMap_apply_fst (f : ℕ →₀ R₂) :
    (freeInfQuotMap k f).1 = Ideal.Quotient.mk (idealX k) (f.sum fun _ r ↦ r) := by
  simp [freeInfQuotMap, Finsupp.linearCombination_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- Second coordinate formula for `freeInfQuotMap`. -/
@[simp] theorem freeInfQuotMap_apply_snd (f : ℕ →₀ R₂) (n : {n : ℕ // 1 ≤ n}) :
    (freeInfQuotMap k f).2 n = Ideal.Quotient.mk (maxIdealXY k) (f n.1) := by
  simp [freeInfQuotMap, Finsupp.lcomapDomain, Ideal.Quotient.mkₐ_eq_mk]

/-- The $k$-linear isomorphism
$(R / (x)) \times (R / \mathfrak{m})^{(\mathbb{N}_{\ge 1})} \simeq_k k[y] \times V$. -/
noncomputable def freeInfTargetLinearEquiv :
    ((R₂ ⧸ idealX k) × V₂) ≃ₗ[k] Polynomial k × ({n : ℕ // 1 ≤ n} →₀ k) :=
  LinearEquiv.prodCongr (quotIdealXAlgEquiv k).toLinearEquiv
    (Finsupp.mapRange.linearEquiv (quotMaxIdealXYAlgEquiv k).toLinearEquiv)

/-- Under `freeInfTargetLinearEquiv`, the first coordinate of `freeInfQuotMap k f` is
$(\sum_n f_n)(0, y)$. -/
theorem freeInfTargetLinearEquiv_freeInfQuotMap_fst (f : ℕ →₀ R₂) :
    (freeInfTargetLinearEquiv k (freeInfQuotMap k f)).1 =
      MvPolynomial.aeval ![0, Polynomial.X] (f.sum fun _ r ↦ r) := by
  simp [freeInfTargetLinearEquiv]

/-- Under `freeInfTargetLinearEquiv`, the second coordinate of `freeInfQuotMap k f` at $n \ge 1$ is
$f_n(0, 0)$. -/
theorem freeInfTargetLinearEquiv_freeInfQuotMap_snd (f : ℕ →₀ R₂) (n : {n : ℕ // 1 ≤ n}) :
    (freeInfTargetLinearEquiv k (freeInfQuotMap k f)).2 n = MvPolynomial.eval 0 (f n.1) := by
  simp [freeInfTargetLinearEquiv]

/-- The map `freeInfQuotMap k` is surjective. -/
theorem surjective_freeInfQuotMap : Function.Surjective (freeInfQuotMap k) := by
  intro ⟨u, v⟩; obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective u
  let w : {n : ℕ // 1 ≤ n} →₀ R₂ :=
    v.mapRange (fun z ↦ MvPolynomial.C (quotMaxIdealXYAlgEquiv k z)) (by simp)
  let emb : ℕ →₀ R₂ := Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ w
  let s : R₂ := emb.sum (fun _ r ↦ r)
  refine ⟨Finsupp.single (0 : ℕ) (r₀ - s) + emb, Prod.ext ?_ ?_⟩
  · have hsum : (Finsupp.single (0 : ℕ) (r₀ - s) + emb).sum (fun _ r ↦ r) = r₀ := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      exact sub_add_cancel r₀ s
    rw [freeInfQuotMap_apply_fst, hsum]
  · ext n
    have hfn : (Finsupp.single (0 : ℕ) (r₀ - s) + emb) n.1 =
        MvPolynomial.C (quotMaxIdealXYAlgEquiv k (v n)) := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Nat.ne_of_gt n.2), zero_add]
      exact Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩ w n
    rw [freeInfQuotMap_apply_snd, hfn, ← quotMaxIdealXYAlgEquiv_symm_apply,
      AlgEquiv.symm_apply_apply]

/-- The kernel of `freeInfQuotMap k` equals `freeInfSubmodule k`. -/
theorem ker_freeInfQuotMap : LinearMap.ker (freeInfQuotMap k) = freeInfSubmodule k := by
  ext f
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mem_freeInfSubmodule_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hsum, hall⟩ ↦ ⟨by simp [Ideal.Quotient.eq_zero_iff_mem, hsum],
      by ext n; simp [Ideal.Quotient.eq_zero_iff_mem, hall n.1]⟩⟩
  rw [freeInfQuotMap_apply_fst, Ideal.Quotient.eq_zero_iff_mem] at h1
  have hpos : ∀ n : ℕ, 1 ≤ n → f n ∈ maxIdealXY k := fun n hn ↦ by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using congrArg (fun x : V₂ ↦ x ⟨n, hn⟩) h2
  exact ⟨h1, fun n ↦ Nat.eq_zero_or_pos n |>.elim (fun h ↦ h ▸
    apply_zero_mem_maxIdealXY_of_sum_mem k h1 hpos) (hpos n)⟩

/-- The $R$-linear isomorphism
$M / N \simeq_R (R / (x)) \times (R / \mathfrak{m})^{(\mathbb{N}_{\ge 1})}$. -/
noncomputable def quotientFreeInfEquiv :
    ((ℕ →₀ R₂) ⧸ freeInfSubmodule k) ≃ₗ[R₂] (R₂ ⧸ idealX k) × V₂ :=
  (Submodule.quotEquivOfEq _ _ (ker_freeInfQuotMap k).symm).trans
    (LinearMap.quotKerEquivOfSurjective (freeInfQuotMap k) (surjective_freeInfQuotMap k))

/-- Quotient evaluation formula for `quotientFreeInfEquiv`. -/
@[simp] theorem quotientFreeInfEquiv_mk (f : ℕ →₀ R₂) :
    quotientFreeInfEquiv k (Submodule.Quotient.mk f) = freeInfQuotMap k f := by
  simp [quotientFreeInfEquiv]

/-- $(R / (x)) \times (R / \mathfrak{m})^{(\mathbb{N}_{\ge 1})}$ is a colon-semiprime $R$-module.
-/
theorem isColonSemiprimeModule_freeInfTarget :
    IsColonSemiprimeModule R₂ ((R₂ ⧸ idealX k) × V₂) :=
  IsColonSemiprimeModule.prod (isPrimeModule_quotient_idealX k).isColonSemiprimeModule
    (isPrimeModule_quotient_maxIdealXY k).isColonSemiprimeModule.finsupp

/-- In Example `ex:freeinf`, $N$ is a colon-semiprime submodule of $R^{(\mathbb{N})}$. -/
theorem isColonSemiprime_freeInfSubmodule : IsColonSemiprime (freeInfSubmodule k) := by
  rw [isColonSemiprime_iff_quotient, isColonSemiprimeModule_congr (quotientFreeInfEquiv k)]
  exact isColonSemiprimeModule_freeInfTarget k

/-- In $M / N$, $\mathrm{Ann}_R(1, 0) = (x)$. -/
theorem bot_colon_one_zero_freeInfTarget :
    (⊥ : Submodule R₂ ((R₂ ⧸ idealX k) × V₂)).colon {(1, 0)} = idealX k := by
  ext r; simp [mem_colon_singleton, qsmul_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- In $M / N$, $\mathrm{Ann}_R(0, v) = \mathfrak{m}$ for every $0 \neq v \in V$. -/
theorem bot_colon_zero_snd_freeInfTarget {v : V₂} (hv : v ≠ 0) :
    (⊥ : Submodule R₂ ((R₂ ⧸ idealX k) × V₂)).colon {(0, v)} = maxIdealXY k := by
  ext r; rw [mem_colon_singleton, mem_bot, Prod.smul_mk, smul_zero, Prod.mk_eq_zero,
    eq_self, true_and]
  refine ⟨fun h ↦ ?_, fun hr ↦ by ext n; simp [qsmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr]⟩
  obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hrn : Ideal.Quotient.mk (maxIdealXY k) r * v n = 0 := by
    simpa [qsmul_eq] using congrArg (fun w : V₂ ↦ w n) h
  have _ := Ideal.Quotient.isDomain (maxIdealXY k)
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hrn).resolve_right (by simpa using hn))

/-- The colon ideal $(N : e_0)$ equals $(x)$. -/
theorem freeInfSubmodule_colon_single_zero :
    (freeInfSubmodule k).colon {Finsupp.single 0 (1 : R₂)} = idealX k := by
  ext r; rw [mem_colon_singleton, mem_freeInfSubmodule_iff]
  refine ⟨fun ⟨hsum, _⟩ ↦ by simpa using hsum, fun hr ↦ ⟨by simpa using hr, fun n ↦ ?_⟩⟩
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*, idealX_le_maxIdealXY k hr]

/-- The colon ideal $(N : e_0 - e_1)$ equals $\mathfrak{m} = (x, y)$. -/
theorem freeInfSubmodule_colon_single_zero_sub_one :
    (freeInfSubmodule k).colon {Finsupp.single 0 (1 : R₂) - Finsupp.single 1 1} = maxIdealXY k := by
  ext r; rw [mem_colon_singleton, mem_freeInfSubmodule_iff]
  refine ⟨fun ⟨_, hall⟩ ↦ by simpa using hall 0, fun hr ↦ ⟨?_, fun n ↦ ?_⟩⟩
  · rw [smul_sub, Finsupp.sum_sub_index (fun _ _ _ ↦ rfl)]; simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hr
    · rcases eq_or_ne n 1 with rfl | hn1 <;> simp [*, (maxIdealXY k).neg_mem hr]

/-- $(x)$ is a minimal prime over $(N : e_0)$. -/
theorem idealX_mem_minimalPrimes_colon_single_zero :
    idealX k ∈ ((freeInfSubmodule k).colon {Finsupp.single 0 (1 : R₂)}).minimalPrimes := by
  rw [freeInfSubmodule_colon_single_zero]; exact ⟨⟨isPrime_idealX k, le_rfl⟩, fun _ hp _ ↦ hp.2⟩

/-- $\mathfrak{m} = (x, y)$ is a minimal prime over $(N : e_0 - e_1)$. -/
theorem maxIdealXY_mem_minimalPrimes_colon_single_zero_sub_one :
    maxIdealXY k ∈ ((freeInfSubmodule k).colon
      {Finsupp.single 0 (1 : R₂) - Finsupp.single 1 1}).minimalPrimes := by
  rw [freeInfSubmodule_colon_single_zero_sub_one]
  exact ⟨⟨isPrime_maxIdealXY k, le_rfl⟩, fun _ hp _ ↦ hp.2⟩

/-- In Example `ex:freeinf`, $N$ is not a prime submodule of $R^{(\mathbb{N})}$. -/
theorem not_isPrime_freeInfSubmodule : ¬ (freeInfSubmodule k).IsPrime := by
  rw [isPrime_iff_quotient]; intro hprime
  have h1 : (freeInfSubmodule k).mkQ (Finsupp.single 0 1) ≠ 0 := fun h0 ↦
    (isPrime_idealX k).ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using ((Submodule.Quotient.mk_eq_zero _).mp h0).1) isUnit_one)
  have h2 : (freeInfSubmodule k).mkQ (Finsupp.single 0 1 - Finsupp.single 1 1) ≠ 0 := fun h0 ↦
    (isPrime_maxIdealXY k).ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using ((Submodule.Quotient.mk_eq_zero _).mp h0).2 0) isUnit_one)
  have heq := (hprime.bot_colon_singleton_eq_annihilator h1).trans
    (hprime.bot_colon_singleton_eq_annihilator h2).symm
  rw [← colon_singleton_eq_bot_colon_quotient, ← colon_singleton_eq_bot_colon_quotient,
    freeInfSubmodule_colon_single_zero, freeInfSubmodule_colon_single_zero_sub_one] at heq
  exact (idealX_lt_maxIdealXY k).ne heq

/-- The submodule $\{f \in R^{(\mathbb{N})} : \sum_n f_n \in (x)\}$ equal to $K(N, (x))$. -/
noncomputable def freeInfSumSubmodule : Submodule R₂ (ℕ →₀ R₂) :=
  Submodule.comap (Finsupp.linearCombination R₂ fun _ : ℕ ↦ 1) (idealX k)

/-- Definitional unfolding of `freeInfSumSubmodule`. -/
theorem freeInfSumSubmodule_def : freeInfSumSubmodule k =
    Submodule.comap (Finsupp.linearCombination R₂ fun _ : ℕ ↦ 1) (idealX k) := by rfl

/-- Membership characterization for `freeInfSumSubmodule`. -/
@[simp] theorem mem_freeInfSumSubmodule_iff {f : ℕ →₀ R₂} :
    f ∈ freeInfSumSubmodule k ↔ f.sum (fun _ r ↦ r) ∈ idealX k := by
  simp [freeInfSumSubmodule, Finsupp.linearCombination_apply]

/-- In Example `ex:freeinf`, $N + (x) M = N$. -/
theorem freeInfSubmodule_sup_idealX_smul_top :
    freeInfSubmodule k ⊔ idealX k • (⊤ : Submodule R₂ (ℕ →₀ R₂)) = freeInfSubmodule k :=
  sup_eq_left.mpr fun _ hf ↦ let h := (mem_smul_top_finsupp_iff _).mp hf
    ⟨Ideal.sum_mem _ fun n _ ↦ h n, fun n ↦ idealX_le_maxIdealXY k (h n)⟩

/-- In Example `ex:freeinf`, $K(N, (x)) = \{f \in R^{(\mathbb{N})} : \sum_n f_n \in (x)\}$. -/
theorem primeComponent_freeInfSubmodule_idealX :
    primeComponent (freeInfSubmodule k) (idealX k) = freeInfSumSubmodule k := by
  ext f; rw [mem_primeComponent_iff, freeInfSubmodule_sup_idealX_smul_top,
    mem_freeInfSumSubmodule_iff]
  refine ⟨fun ⟨s, hs, hsf⟩ ↦ ?_, fun hf ↦ ⟨MvPolynomial.X 1, X_one_notMem_idealX k, ?_⟩⟩
  · have hsum : s * f.sum (fun _ r ↦ r) ∈ idealX k := by
      simpa [Finsupp.sum_smul_index', Finsupp.mul_sum] using ((mem_freeInfSubmodule_iff k).mp hsf).1
    exact ((isPrime_idealX k).mem_or_mem hsum).resolve_left hs
  · exact ⟨by simpa [Finsupp.sum_smul_index', Finsupp.mul_sum] using (idealX k).mul_mem_left _ hf,
      fun n ↦ (maxIdealXY k).mul_mem_right (f n) ((mem_maxIdealXY_iff k).mpr (by simp))⟩

/-- In Example `ex:freeinf`, $N + \mathfrak{m} M = \mathfrak{m} M$. -/
theorem freeInfSubmodule_sup_maxIdealXY_smul_top :
    freeInfSubmodule k ⊔ maxIdealXY k • (⊤ : Submodule R₂ (ℕ →₀ R₂)) =
      maxIdealXY k • (⊤ : Submodule R₂ (ℕ →₀ R₂)) :=
  sup_eq_right.mpr fun _ hf ↦
    (mem_smul_top_finsupp_iff _).mpr ((mem_freeInfSubmodule_iff k).mp hf).2

/-- In Example `ex:freeinf`, $K(N, \mathfrak{m}) = \mathfrak{m} M$. -/
theorem primeComponent_freeInfSubmodule_maxIdealXY :
    primeComponent (freeInfSubmodule k) (maxIdealXY k) =
      maxIdealXY k • (⊤ : Submodule R₂ (ℕ →₀ R₂)) := by
  refine le_antisymm (fun f hf ↦ ?_) (smul_top_le_primeComponent _ _)
  rw [mem_primeComponent_iff] at hf; obtain ⟨s, hs, hsf⟩ := hf
  rw [freeInfSubmodule_sup_maxIdealXY_smul_top, mem_smul_top_finsupp_iff] at hsf
  exact (mem_smul_top_finsupp_iff _).mpr fun n ↦
    ((isPrime_maxIdealXY k).mem_or_mem (hsf n)).resolve_left hs

/-- $K(N, (x))$ is a prime submodule of $R^{(\mathbb{N})}$. -/
theorem isPrime_primeComponent_freeInfSubmodule_idealX :
    (primeComponent (freeInfSubmodule k) (idealX k)).IsPrime :=
  isPrime_primeComponent_of_ne_top fun htop ↦ (isPrime_idealX k).ne_top <| by
    have he0 : Finsupp.single 0 (1 : R₂) ∈
        primeComponent (freeInfSubmodule k) (idealX k) := htop.symm ▸ mem_top
    rw [primeComponent_freeInfSubmodule_idealX, mem_freeInfSumSubmodule_iff] at he0
    exact Ideal.eq_top_of_isUnit_mem _ (by simpa using he0) isUnit_one

/-- $K(N, \mathfrak{m})$ is a prime submodule of $R^{(\mathbb{N})}$. -/
theorem isPrime_primeComponent_freeInfSubmodule_maxIdealXY :
    (primeComponent (freeInfSubmodule k) (maxIdealXY k)).IsPrime :=
  isPrime_primeComponent_of_ne_top fun htop ↦ (isPrime_maxIdealXY k).ne_top <| by
    have he0 : Finsupp.single 0 (1 : R₂) ∈
        primeComponent (freeInfSubmodule k) (maxIdealXY k) := htop.symm ▸ mem_top
    rw [primeComponent_freeInfSubmodule_maxIdealXY, mem_smul_top_finsupp_iff] at he0
    exact Ideal.eq_top_of_isUnit_mem _ (by simpa using he0 0) isUnit_one

/-- In Example `ex:freeinf`, $N = K(N, (x)) \cap K(N, \mathfrak{m})$ is a prime decomposition. -/
theorem freeInfSubmodule_eq_primeComponent_idealX_inf_maxIdealXY :
    freeInfSubmodule k = primeComponent (freeInfSubmodule k) (idealX k) ⊓
      primeComponent (freeInfSubmodule k) (maxIdealXY k) := by
  rw [primeComponent_freeInfSubmodule_idealX, primeComponent_freeInfSubmodule_maxIdealXY]
  ext f; simp [mem_smul_top_finsupp_iff]

/-- The polynomial ring $R = k[x, y]$ is not a Dedekind domain. -/
theorem not_isDedekindDomain_mvPolynomial_fin_two : ¬ IsDedekindDomain R₂ := fun hdd ↦ by
  have _ := hdd.toIsDedekindRing.toDimensionLEOne
  exact idealX_ne_bot k
    (Ring.DimensionLEOne.eq_bot_of_lt (idealX k) (maxIdealXY k) (idealX_lt_maxIdealXY k))

private lemma false_of_forall_single_mem_span {R A ι : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [Infinite ι] (s : Finset (ι →₀ A)) {a : A} (ha : a ≠ 0)
    (hs : ∀ n : ι, Finsupp.single n a ∈ Submodule.span R (s : Set (ι →₀ A))) : False := by
  classical
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
  have h0 : (Finsupp.single n a) n = 0 := Submodule.span_induction
    (fun g hg ↦ Finsupp.notMem_support_iff.mp fun hgn ↦ hn (Finset.mem_biUnion.mpr ⟨g, hg, hgn⟩))
    rfl (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun r _ _ h ↦ by simp [h]) (hs n)
  exact ha (by simpa using h0)

/-- The free module $M = R^{(\mathbb{N})}$ is not finitely generated over $R = k[x, y]$. -/
theorem not_moduleFinite_finsupp_nat : ¬ Module.Finite R₂ (ℕ →₀ R₂) := fun hfin ↦
  let ⟨s, hs⟩ := hfin.fg_top
  false_of_forall_single_mem_span s one_ne_zero fun _ ↦ hs.symm ▸ mem_top

/-- The submodule $N$ in Example `ex:freeinf` is not finitely generated over $R = k[x, y]$. -/
theorem not_fg_freeInfSubmodule : ¬ (freeInfSubmodule k).FG := fun ⟨s, hs⟩ ↦
  false_of_forall_single_mem_span s (MvPolynomial.X_ne_zero (0 : Fin 2)) fun n ↦ by
    rw [hs, mem_freeInfSubmodule_iff]
    refine ⟨by simpa using (mem_idealX_iff k).mpr dvd_rfl, fun m ↦ ?_⟩
    rcases eq_or_ne n m with rfl | hnm
    · exact (mem_maxIdealXY_iff k).mpr (by simp)
    · rw [Finsupp.single_eq_of_ne hnm.symm]; exact (maxIdealXY k).zero_mem

/-- The quotient $M / N$ in Example `ex:freeinf` is not finitely generated over $R = k[x, y]$. -/
theorem not_moduleFinite_quotient_freeInfSubmodule :
    ¬ Module.Finite R₂ ((ℕ →₀ R₂) ⧸ freeInfSubmodule k) := fun hfin ↦ by
  have _ := Module.Finite.equiv (quotientFreeInfEquiv k)
  obtain ⟨s, hs⟩ := (Module.Finite.of_surjective (LinearMap.snd R₂ (R₂ ⧸ idealX k) V₂)
    LinearMap.snd_surjective).fg_top
  exact false_of_forall_single_mem_span s (one_ne_zero : (1 : R₂ ⧸ maxIdealXY k) ≠ 0)
    fun _ ↦ hs.symm ▸ mem_top

end ExampleFreeInf

end Papers.arxiv_2610_15869
