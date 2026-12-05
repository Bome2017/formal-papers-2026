module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Garnier, Julien Lavauzelle, Jade
   Nardi, Ilaria Zappatore, "New perspectives for code locality in the rank metric",
   arXiv:2607.24295 (v1), https://arxiv.org/abs/2607.24295. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2607_24295.GoodOrePolynomials
public import Papers.arxiv_2607_24295.SingletonBound

/-!
# Tamo--Barg Optimal Rank LRCs, Desarguesian Spreads, and Direct-Sum Comparison

Formalization of Subsection 6.2 of `arXiv:2607.24295v1` (`paper.tex` lines 1525--1609) under
standard Lean axioms:

* **Theorem 6.7**: Optimality of the Tamo--Barg-like rank-metric code
  `tamoBargCode U g r k` (exact `K`-dimension `k`, exact minimum rank distance `n - k + 2 - k / r`,
  `r`-rank local recoverability, and attainment of the Singleton-like LRC bound), together with
  the spread-indexed kernel and distinct-eigenvalue properties of Remark 6.8 (and Remark 6.9's
  `q`-polynomial quotient evaluation in `GoodOrePolynomials.lean`).
* **Example 6.10**: Explicit Desarguesian spread `𝓤 = {α_i E}` for the
  degree-`(r + 1)` subfield `E = fixedSubfield F K (r + 1) ≤ K`, good Ore polynomials
  `g = η τ^{r+1} + ν id`, L-`q^{r+1}`-partially scattered (index `0`) property, exact monomial
  characterization, complete classification of good Ore polynomials for the Desarguesian spread,
  and a concrete non-vacuity instantiation on `GaloisField 2 4 / ZMod 2`.
* **Remark 6.11**: Comparison with direct-sum `F`-diagonalizable
  constructions: every nonzero element of each eigenspace `U_i` has rank locality `r`, whereas an
  explicit `F`-diagonalizable direct sum on `GaloisField 2 4 / ZMod 2` fails to be `1`-rank LRC.
-/

public section

namespace Papers.arxiv_2607_24295

open Module Polynomial TauCeti

/-! ### Theorem 6.7: Optimality of Tamo--Barg-like rank LRCs and Remark 6.8 -/

section TheoremTB

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- For `1 ≤ m`, `1 ≤ r`, and `r ∣ k`, the Singleton-like LRC bound for a `K`-linear code of
`F`-dimension `m * k` equals `n - k + 2 - k / r`. -/
theorem rankSingletonLRCBound_tamoBarg {n m r k : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hrk : r ∣ k) :
    rankSingletonLRCBound n m (m * k) r = (n : ℤ) - (k : ℤ) + 2 - ((k / r : ℕ) : ℤ) := by
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrm_q : ((r * m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hr hm).ne'
  have h1 : ((m * k : ℕ) : ℚ) / (m : ℚ) = ((k : ℤ) : ℚ) := by
    push_cast; rw [mul_div_cancel_left₀ _ hm_q]
  have h2 : ((m * k : ℕ) : ℚ) / ((r * m : ℕ) : ℚ) = (((k / r : ℕ) : ℤ) : ℚ) := by
    have hmk : m * k = (k / r) * (r * m) := by
      calc m * k = m * (r * (k / r)) := by rw [Nat.mul_div_cancel' hrk]
        _ = (k / r) * (r * m) := by ring
    rw [hmk, Nat.cast_mul, mul_div_cancel_right₀ _ hrm_q, Int.cast_natCast]
  rw [rankSingletonLRCBound_def, h1, h2, Int.ceil_intCast, Int.ceil_intCast]

/-- Exact minimum rank distance of the Tamo--Barg rank LRC (`arXiv:2607.24295v1`, Theorem 6.7). -/
theorem minRankDist_tamoBargCode [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r k : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F U) :
    minRankDist (tamoBargCode U g r k) = finrank F U - k + 2 - k / r := by
  have hlow := minRankDist_tamoBargCode_ge (U := U) hg_deg hk hrk hδ
  have hunif := (hasUniformLocalSubspaces_tamoBargCode hr hdvd hcard hle hdim hcov hg_deg hgood hk
    hrk hδ).1
  have hne := tamoBargCode_ne_bot (U := U) hg_deg hk hrk hδ
  have hup := thm_singleton_lrc hne hunif
  rw [finrank_tamoBargCode hg_deg hrk hδ,
    rankSingletonLRCBound_tamoBarg (Module.finrank_pos (R := F) (M := K)) hr hrk] at hup
  have hdiv : 1 ≤ k / r :=
    Nat.div_pos (Nat.le_of_dvd hk hrk) (Nat.pos_of_ne_zero fun h ↦ by omega)
  omega

/-- Theorem 6.7 (`arXiv:2607.24295v1`, `paper.tex` lines 1533--1568):
given a spread-covering family `𝓤` of `(r + 1)`-dimensional `F`-subspaces of `U ≤ K` and a good
Ore polynomial `g` of `q`-degree `r + 1`, the Tamo--Barg-like code `tamoBargCode U g r k` is an
optimal `r`-rank locally recoverable code of `K`-dimension `k` and minimum rank distance
`dim_F U - k + 2 - k / r`. -/
theorem thm_TB [FiniteDimensional F K] {ι : Type*} [Fintype ι] {U : Submodule F K} {r k : ℕ}
    (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U) {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F U) :
    finrank K (tamoBargCodeK U g r k) = k ∧
      finrank F (tamoBargCode U g r k) = finrank F K * k ∧
      minRankDist (tamoBargCode U g r k) = finrank F U - k + 2 - k / r ∧
      IsRankLRC (tamoBargCode U g r k) r ∧
      IsOptimalRankLRC (tamoBargCode U g r k) r := by
  have hdimK := finrank_tamoBargCodeK (U := U) hg_deg hrk hδ
  have hdimF := finrank_tamoBargCode (U := U) hg_deg hrk hδ
  have hdist := minRankDist_tamoBargCode hr hdvd hcard hle hdim hcov hg_deg hgood hk hrk hδ
  have hlrc := isRankLRC_tamoBargCode hr hdvd hcard hle hdim hcov hg_deg hgood hk hrk hδ
  have hne := tamoBargCode_ne_bot (U := U) hg_deg hk hrk hδ
  have hdiv : 1 ≤ k / r :=
    Nat.div_pos (Nat.le_of_dvd hk hrk) (Nat.pos_of_ne_zero fun h ↦ by omega)
  refine ⟨hdimK, hdimF, hdist, hlrc, ?_⟩
  rw [isOptimalRankLRC_def, hdimF,
    rankSingletonLRCBound_tamoBarg (Module.finrank_pos (R := F) (M := K)) hr hrk]
  exact ⟨hne, hr, hlrc, by omega⟩

/-- Remark 6.8 (`arXiv:2607.24295v1`, `paper.tex` lines 1571--1573): for a spread-covering family
`𝓤` and a good `q`-polynomial `g` of `q`-degree `r + 1` with eigenvalue function `lam : ι → K`,
each `𝓤 i` equals `ker(g - C (lam i))` and the eigenvalues `lam i` are pairwise distinct. -/
theorem thm_TB_ker_and_distinct_eigenvalues [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r : ℕ} {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    {lam : ι → K} (hgood : ∀ i : ι, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam i * u) :
    (∀ i : ι, LinearMap.ker (oreEvalEnd (g - OreExtension.C (lam i))) = 𝓤 i) ∧
      Function.Injective lam := by
  obtain ⟨hpair, _⟩ := pairwise_disjoint_of_spread_family hcard hle hdim hcov
  refine ⟨fun i ↦ (eq_ker_of_good_orePoly (by omega) (hdim i) hg_deg (hgood i)).1, fun i j hij ↦ ?_⟩
  by_contra hne
  exact eigenvalue_ne_of_good_orePoly_of_disjoint (by omega) (hpair hne) (hdim i) (hdim j)
    hg_deg (hgood i) (hgood j) hij

end TheoremTB

/-! ### Example 6.10: Desarguesian spread, good Ore polynomials, and partial scatteredness -/

section DesarguesianSpread

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma frobenius_pow_apply (d : ℕ) (x : K) :
    ((FiniteField.frobeniusAlgHom F K) ^ d) x = x ^ (Fintype.card F ^ d) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

/-- The fixed intermediate field `E = {x ∈ K | x ^ (|F| ^ d) = x}` of the `d`-th power of the
`F`-Frobenius endomorphism of `K`. -/
def fixedSubfield (d : ℕ) : IntermediateField F K where
  carrier := {x : K | x ^ (Fintype.card F ^ d) = x}
  zero_mem' := zero_pow (Nat.pow_pos Fintype.card_pos).ne'
  one_mem' := one_pow _
  add_mem' {x y} hx hy := by
    change (x + y) ^ (Fintype.card F ^ d) = x + y
    rw [← frobenius_pow_apply F K d, map_add, frobenius_pow_apply, frobenius_pow_apply, hx, hy]
  mul_mem' {x y} hx hy := by
    change (x * y) ^ (Fintype.card F ^ d) = x * y; rw [mul_pow, hx, hy]
  inv_mem' {x} hx := by
    change x⁻¹ ^ (Fintype.card F ^ d) = x⁻¹; rw [inv_pow, hx]
  algebraMap_mem' a := by
    change (algebraMap F K a) ^ (Fintype.card F ^ d) = algebraMap F K a
    rw [← frobenius_pow_apply F K d, AlgHom.commutes]

variable {F K}

@[simp] theorem mem_fixedSubfield_iff {d : ℕ} {x : K} :
    x ∈ fixedSubfield F K d ↔ x ^ (Fintype.card F ^ d) = x := by rfl

private lemma poly_X_pow_sub_X_dvd_of_dvd {q d m : ℕ} (hq : 1 < q) (hd : 1 ≤ d) (hdm : d ∣ m) :
    (X ^ (q ^ d) - X : K[X]) ∣ (X ^ (q ^ m) - X : K[X]) := by
  rcases hdm with ⟨k, rfl⟩
  have hqd : 1 < q ^ d := one_lt_pow₀ hq (by omega)
  have h1 : (q ^ d - 1) ∣ ((q ^ d) ^ k - 1) := by
    have hmul : (q ^ d - 1) * (∑ j ∈ Finset.range k, (q ^ d) ^ j) = (q ^ d) ^ k - 1 := by
      clear hd; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        have := Nat.one_le_pow k (q ^ d) hqd.le
        have := Nat.le_mul_of_pos_right ((q ^ d) ^ k) (by omega : 0 < q ^ d)
        have hsub : (q ^ d - 1) * (q ^ d) ^ k = (q ^ d) ^ k * q ^ d - (q ^ d) ^ k := by
          rw [Nat.sub_mul, one_mul, mul_comm]
        omega
    exact ⟨∑ j ∈ Finset.range k, (q ^ d) ^ j, hmul.symm⟩
  rcases h1 with ⟨s, hs⟩
  have hfactor : ∀ N : ℕ, 1 ≤ N → (X ^ N - X : K[X]) = X * (X ^ (N - 1) - 1) := fun N hN ↦ by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hN]
  have hqm : 1 ≤ q ^ (d * k) := Nat.one_le_pow _ _ hq.le
  rw [hfactor _ hqd.le, hfactor _ hqm]
  refine mul_dvd_mul_left X ?_
  rw [pow_mul, hs, pow_mul]
  exact sub_one_dvd_pow_sub_one (X ^ (q ^ d - 1) : K[X]) s

/-- When `1 ≤ d` and `d ∣ dim_F K`, the fixed subfield `fixedSubfield F K d` has `F`-dimension `d`
(and hence cardinality `|F| ^ d`). -/
theorem finrank_fixedSubfield [FiniteDimensional F K] {d : ℕ} (hd : 1 ≤ d)
    (hdm : d ∣ finrank F K) : finrank F (fixedSubfield F K d) = d := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  set q := Fintype.card F; set m := finrank F K; have hq : 1 < q := Fintype.one_lt_card
  have hcardK : Fintype.card K = q ^ m := Module.card_eq_pow_finrank (K := F) (V := K)
  set P : K[X] := X ^ (q ^ d) - X; set R : K[X] := X ^ (q ^ m) - X
  have hqd_gt : 1 < q ^ d := one_lt_pow₀ hq (by omega)
  have hqm_gt : 1 < q ^ m := one_lt_pow₀ hq (Module.finrank_pos (R := F) (M := K)).ne'
  have hP_deg : P.natDegree = q ^ d := by
    rw [show P = X ^ (q ^ d) + (-X) by dsimp only [P]; rw [sub_eq_add_neg],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hqd_gt]),
      Polynomial.natDegree_X_pow]
  have hR_deg : R.natDegree = q ^ m := by
    rw [show R = X ^ (q ^ m) + (-X) by dsimp only [R]; rw [sub_eq_add_neg],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hqm_gt]),
      Polynomial.natDegree_X_pow]
  have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  obtain ⟨Q, hRQ⟩ := poly_X_pow_sub_X_dvd_of_dvd (K := K) hq hd hdm
  have hRQ' : R = P * Q := hRQ
  have hP_ne : P ≠ 0 := fun h0 ↦ hR_ne (by rw [hRQ', h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hR_ne (by rw [hRQ', h0, mul_zero])
  have hR_roots : R.roots = Finset.univ.val := by
    rw [show R = X ^ Fintype.card K - X by dsimp only [R]; rw [hcardK]]
    exact FiniteField.roots_X_pow_card_sub_X K
  have hroots_eq : P.roots + Q.roots = Finset.univ.val := by
    rw [← Polynomial.roots_mul (mul_ne_zero hP_ne hQ_ne), ← hRQ', hR_roots]
  have hP_nodup : P.roots.Nodup :=
    Multiset.nodup_of_le (hroots_eq ▸ Multiset.le_add_right P.roots Q.roots) Finset.univ.nodup
  have hdeg_add : P.natDegree + Q.natDegree = q ^ m := by
    rw [← Polynomial.natDegree_mul hP_ne hQ_ne, ← hRQ', hR_deg]
  have hcard_add : P.roots.card + Q.roots.card = q ^ m := by
    rw [← Multiset.card_add, hroots_eq, ← Finset.card_def, Finset.card_univ, hcardK]
  have hP_roots_card : P.roots.card = q ^ d := by
    have := Polynomial.card_roots' P; have := Polynomial.card_roots' Q; omega
  have hE_fin : Fintype.card (fixedSubfield F K d) = P.roots.toFinset.card := by
    rw [← Fintype.card_coe P.roots.toFinset]
    refine Fintype.card_of_bijective (f := fun x : fixedSubfield F K d ↦
      (⟨x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, sub_eq_zero]
        exact mem_fixedSubfield_iff.mp x.2))⟩ : P.roots.toFinset))
      ⟨fun a b h ↦ Subtype.ext (congrArg (fun z : P.roots.toFinset ↦ (z : K)) h),
        fun ⟨y, hy⟩ ↦ ?_⟩
    have hy_root := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hy)
    exact ⟨⟨y, by simpa [P, sub_eq_zero] using hy_root⟩, rfl⟩
  rw [Multiset.toFinset_card_of_nodup hP_nodup, hP_roots_card,
    Module.card_eq_pow_finrank (K := F) (V := fixedSubfield F K d)] at hE_fin
  exact Nat.pow_right_injective hq hE_fin

end DesarguesianSpread

section DesarguesianSpreadSubspaces

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The subgroup `Eˣ` of `Kˣ` consisting of nonzero elements of an intermediate field `E ≤ K`. -/
def intermediateFieldUnitSubgroup (E : IntermediateField F K) : Subgroup Kˣ where
  carrier := {u : Kˣ | (u : K) ∈ E}
  one_mem' := E.one_mem
  mul_mem' hx hy := E.mul_mem hx hy
  inv_mem' hx := by simpa using E.inv_mem hx

@[simp] theorem mem_intermediateFieldUnitSubgroup_iff {E : IntermediateField F K} {u : Kˣ} :
    u ∈ intermediateFieldUnitSubgroup E ↔ (u : K) ∈ E := by rfl

/-- Coset index type `Kˣ / Eˣ` for the Desarguesian spread associated with `E ≤ K`. -/
abbrev DesarguesianIndex (E : IntermediateField F K) :=
  Kˣ ⧸ intermediateFieldUnitSubgroup E

private lemma cosetSubspace_eq_of_rel (E : IntermediateField F K) {α₁ α₂ : Kˣ}
    (h : α₁⁻¹ * α₂ ∈ intermediateFieldUnitSubgroup E) :
    E.toSubmodule.map (Algebra.lmul F K (α₁ : K)) =
      E.toSubmodule.map (Algebra.lmul F K (α₂ : K)) := by
  have he : ((α₁⁻¹ * α₂ : Kˣ) : K) ∈ E := h
  have he' : ((α₂⁻¹ * α₁ : Kˣ) : K) ∈ E := E.inv_mem he |> fun h' ↦ by
    simpa [mul_inv_rev] using h'
  ext x
  simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra]
  change (∃ y ∈ E, (α₁ : K) * y = x) ↔ ∃ y ∈ E, (α₂ : K) * y = x
  refine ⟨fun ⟨y, hyE, hyx⟩ ↦ ⟨((α₂⁻¹ * α₁ : Kˣ) : K) * y, E.mul_mem he' hyE, ?_⟩,
    fun ⟨y, hyE, hyx⟩ ↦ ⟨((α₁⁻¹ * α₂ : Kˣ) : K) * y, E.mul_mem he hyE, ?_⟩⟩
  · rw [← hyx]; simp [← mul_assoc]
  · rw [← hyx]; simp [← mul_assoc]

/-- The canonical Desarguesian spread subspace `α_i E ≤ K` attached to a coset
`i ∈ Kˣ / Eˣ` (`arXiv:2607.24295v1`, `paper.tex` lines 1581--1583, `\label{ex:desarguian}`). -/
def desarguesianSubspace (E : IntermediateField F K) (i : DesarguesianIndex E) : Submodule F K :=
  Quotient.liftOn' i (fun α : Kˣ ↦ E.toSubmodule.map (Algebra.lmul F K (α : K)))
    fun _ _ h ↦ cosetSubspace_eq_of_rel E (QuotientGroup.leftRel_apply.mp h)

@[simp] theorem desarguesianSubspace_mk (E : IntermediateField F K) (α : Kˣ) :
    desarguesianSubspace E (QuotientGroup.mk α) =
      E.toSubmodule.map (Algebra.lmul F K (α : K)) := by
  change Quotient.liftOn' (Quotient.mk'' α : DesarguesianIndex E) _ _ = _
  rfl

theorem mem_desarguesianSubspace_mk_iff {E : IntermediateField F K} {α : Kˣ} {u : K} :
    u ∈ desarguesianSubspace E (QuotientGroup.mk α) ↔ ∃ x ∈ E, (α : K) * x = u := by
  simp [desarguesianSubspace_mk]

/-- Every Desarguesian spread subspace `α_i E` has `F`-dimension `dim_F E`. -/
theorem finrank_desarguesianSubspace (E : IntermediateField F K)
    (i : DesarguesianIndex E) : finrank F (desarguesianSubspace E i) = finrank F E := by
  refine Quotient.inductionOn' i fun α ↦ ?_
  rw [show Quotient.mk'' α = QuotientGroup.mk α from rfl, desarguesianSubspace_mk]
  have hinj : Function.Injective ((Algebra.lmul F K (α : K)).comp E.toSubmodule.subtype) :=
    fun x y h ↦ Subtype.ext (mul_left_cancel₀ α.ne_zero h)
  have hrng : LinearMap.range ((Algebra.lmul F K (α : K)).comp E.toSubmodule.subtype) =
      E.toSubmodule.map (Algebra.lmul F K (α : K)) := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩
  rw [← hrng, LinearMap.finrank_range_of_inj hinj]; rfl

/-- The Desarguesian spread subspaces cover `K` (hence `⊤ : Submodule F K`). -/
theorem desarguesianSubspace_cover (E : IntermediateField F K) (u : K) :
    ∃ i : DesarguesianIndex E, u ∈ desarguesianSubspace E i := by
  by_cases hu : u = 0
  · exact ⟨QuotientGroup.mk 1, hu ▸ Submodule.zero_mem _⟩
  · exact ⟨QuotientGroup.mk (Units.mk0 u hu),
      mem_desarguesianSubspace_mk_iff.mpr ⟨1, E.one_mem, by simp⟩⟩

/-- Cardinality identity `|Kˣ / Eˣ| * (|F|^{dim_F E} - 1) = |F|^{dim_F K} - 1`. -/
theorem card_desarguesianIndex_mul [Fintype F] [FiniteDimensional F K] (E : IntermediateField F K)
    [Fintype (DesarguesianIndex E)] :
    Fintype.card (DesarguesianIndex E) * (Fintype.card F ^ finrank F E - 1) =
      Fintype.card F ^ finrank F K - 1 := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  have hlag := Subgroup.card_mul_index (intermediateFieldUnitSubgroup E)
  rw [Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := K)]
    at hlag
  have hsub_card :
      Fintype.card (intermediateFieldUnitSubgroup E) = Fintype.card F ^ finrank F E - 1 := by
    have hE_units : Fintype.card (intermediateFieldUnitSubgroup E) = Fintype.card Eˣ := by
      refine Fintype.card_of_bijective
        (f := fun u : intermediateFieldUnitSubgroup E ↦ Units.mk0 (⟨u.1.1, u.2⟩ : E)
          fun h ↦ u.1.ne_zero (congrArg Subtype.val h))
        ⟨fun a b h ↦ Subtype.ext (Units.ext (congrArg (fun x : Eˣ ↦ (x : E).1) h)),
          fun e ↦ ⟨⟨Units.mk0 (e : E).1 (fun h ↦ e.ne_zero (Subtype.ext h)), (e : E).2⟩,
            Units.ext (Subtype.ext rfl)⟩⟩
    rw [hE_units, Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := E)]
  rw [mul_comm, ← hsub_card]; exact hlag

/-- The Desarguesian family `{α_i E}` is a projective `(dim_F E)`-spread of `K`. -/
theorem isSpread_desarguesian (E : IntermediateField F K) :
    Projectivization.IsSpread (finrank F E) (Set.range (desarguesianSubspace E)) := by
  refine ⟨⟨fun _ ⟨i, hi⟩ ↦ hi ▸ finrank_desarguesianSubspace E i, ?_⟩,
    fun u _ ↦ let ⟨i, hi⟩ := desarguesianSubspace_cover E u; ⟨_, ⟨i, rfl⟩, hi⟩⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  refine Quotient.inductionOn₂' i j (fun α β hne' ↦
    Submodule.disjoint_def.mpr fun x hxα hxβ ↦ ?_) hne
  by_contra hx0
  rw [show Quotient.mk'' α = QuotientGroup.mk α from rfl, mem_desarguesianSubspace_mk_iff] at hxα
  rw [show Quotient.mk'' β = QuotientGroup.mk β from rfl, mem_desarguesianSubspace_mk_iff] at hxβ
  obtain ⟨y₁, hy₁E, hy₁⟩ := hxα; obtain ⟨y₂, hy₂E, hy₂⟩ := hxβ
  have hy₂0 : y₂ ≠ 0 := fun h0 ↦ hx0 (hy₂.symm.trans (by simp [h0]))
  have hrel : α⁻¹ * β ∈ intermediateFieldUnitSubgroup E := by
    rw [mem_intermediateFieldUnitSubgroup_iff]
    have heq : ((α⁻¹ * β : Kˣ) : K) = y₁ * y₂⁻¹ := by
      have : (β : K) * y₂ = (α : K) * y₁ := hy₂.trans hy₁.symm
      calc ((α⁻¹ * β : Kˣ) : K) = (α : K)⁻¹ * (β : K) := by simp
        _ = (α : K)⁻¹ * ((β : K) * y₂) * y₂⁻¹ := by field_simp [hy₂0]
        _ = (α : K)⁻¹ * ((α : K) * y₁) * y₂⁻¹ := by rw [this]
        _ = y₁ * y₂⁻¹ := by field_simp [α.ne_zero]
    rw [heq]; exact E.mul_mem hy₁E (E.inv_mem hy₂E)
  exact hne' (by
    rw [show Quotient.mk'' α = QuotientGroup.mk α from rfl,
      show Quotient.mk'' β = QuotientGroup.mk β from rfl,
      desarguesianSubspace_mk, desarguesianSubspace_mk]
    exact cosetSubspace_eq_of_rel E hrel)

end DesarguesianSpreadSubspaces

section DesarguesianOre

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The canonical binomial good Ore polynomial `g = η τ^{r+1} + ν · id` for the Desarguesian
spread (`arXiv:2607.24295v1`, `paper.tex` lines 1584--1589, `\label{ex:desarguian}`). -/
noncomputable def desarguesianGoodOre (η ν : K) (r : ℕ) : OrePoly F K :=
  OreExtension.monomial (r + 1) η + OreExtension.monomial 0 ν

theorem desarguesianGoodOre_def (η ν : K) (r : ℕ) :
    desarguesianGoodOre (F := F) η ν r =
      OreExtension.monomial (r + 1) η + OreExtension.monomial 0 ν := by rfl

@[simp] theorem oreEvalEnd_desarguesianGoodOre_apply (η ν : K) (r : ℕ) (x : K) :
    oreEvalEnd (desarguesianGoodOre (F := F) η ν r) x =
      η * x ^ (Fintype.card F ^ (r + 1)) + ν * x := by
  simp [desarguesianGoodOre_def]

/-- For `η ≠ 0`, `desarguesianGoodOre η ν r` has `q`-degree `r + 1`. -/
theorem qDeg_desarguesianGoodOre {η : K} (hη : η ≠ 0) (ν : K) (r : ℕ) :
    qDeg (desarguesianGoodOre (F := F) η ν r) = r + 1 := by
  refine le_antisymm ?_ ?_
  · rw [desarguesianGoodOre_def]
    refine (qDeg_add_le _ _).trans (max_le ?_ ?_)
    · rw [qDeg_def (F := F) (K := K)]; exact OreExtension.natDegree_monomial_le (r + 1) η
    · rw [qDeg_def (F := F) (K := K)]
      exact (OreExtension.natDegree_monomial_le 0 ν).trans (Nat.zero_le _)
  · rw [qDeg_def (F := F) (K := K)]
    refine OreExtension.le_natDegree_of_ne_zero ?_
    rw [desarguesianGoodOre_def, OreExtension.coeff_add, OreExtension.coeff_monomial,
      OreExtension.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (by omega), add_zero]
    exact hη

/-- On each Desarguesian spread subspace `α_i E` (`E = fixedSubfield F K (r + 1)`),
`g = η τ^{r+1} + ν id` acts as multiplication by `η α_i^{q^{r+1} - 1} + ν`
(`arXiv:2607.24295v1`, `paper.tex` lines 1584--1589). -/
theorem eval_desarguesianGoodOre_on_desarguesianSubspace (η ν : K) (r : ℕ) (α : Kˣ)
    {u : K} (hu : u ∈ desarguesianSubspace (fixedSubfield F K (r + 1)) (QuotientGroup.mk α)) :
    oreEvalEnd (desarguesianGoodOre (F := F) η ν r) u =
      (η * (α : K) ^ (Fintype.card F ^ (r + 1) - 1) + ν) * u := by
  obtain ⟨x, hxE, rfl⟩ := mem_desarguesianSubspace_mk_iff.mp hu
  have hxpow : x ^ (Fintype.card F ^ (r + 1)) = x := mem_fixedSubfield_iff.mp hxE
  have hαpow : (α : K) ^ (Fintype.card F ^ (r + 1)) =
      (α : K) ^ (Fintype.card F ^ (r + 1) - 1) * (α : K) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ Fintype.card_pos)]
  rw [oreEvalEnd_desarguesianGoodOre_apply, mul_pow, hxpow, hαpow]; ring

/-- Example 6.9 (`arXiv:2607.24295v1`, `paper.tex` lines 1581--1599, `\label{ex:desarguian}`):
for any finite extension `K / F` with `(r + 1) ∣ dim_F K`, any `η ≠ 0`, `ν ∈ K`, and `1 ≤ k`
with `r ∣ k` and `k + k / r - 2 < dim_F K`, the Desarguesian Tamo--Barg code
`tamoBargCode ⊤ (desarguesianGoodOre η ν r) r k` is an optimal `r`-rank LRC of `K`-dimension `k`
and minimum rank distance `dim_F K - k + 2 - k / r`. -/
theorem ex_desarguesian_tamoBarg [FiniteDimensional F K] {r k : ℕ} (hr : 1 ≤ r)
    (hdvd : (r + 1) ∣ finrank F K) {η : K} (hη : η ≠ 0) (ν : K) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F K) :
    finrank K (tamoBargCodeK (⊤ : Submodule F K) (desarguesianGoodOre (F := F) η ν r) r k) = k ∧
      finrank F (tamoBargCode (⊤ : Submodule F K) (desarguesianGoodOre (F := F) η ν r) r k) =
        finrank F K * k ∧
      minRankDist (tamoBargCode (⊤ : Submodule F K) (desarguesianGoodOre (F := F) η ν r) r k) =
        finrank F K - k + 2 - k / r ∧
      IsRankLRC (tamoBargCode (⊤ : Submodule F K) (desarguesianGoodOre (F := F) η ν r) r k) r ∧
      IsOptimalRankLRC
        (tamoBargCode (⊤ : Submodule F K) (desarguesianGoodOre (F := F) η ν r) r k) r := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  set E := fixedSubfield F K (r + 1)
  let _ : Fintype (DesarguesianIndex E) := Fintype.ofFinite _
  have hE_dim : finrank F E = r + 1 := finrank_fixedSubfield (by omega) hdvd
  have hcard : Fintype.card (DesarguesianIndex E) * (Fintype.card F ^ (r + 1) - 1) =
      Fintype.card F ^ finrank F (⊤ : Submodule F K) - 1 := by
    rw [finrank_top, ← hE_dim]; exact card_desarguesianIndex_mul E
  have hgood : ∀ i : DesarguesianIndex E,
      ∃ lam : K, ∀ u ∈ desarguesianSubspace E i,
        oreEvalEnd (desarguesianGoodOre (F := F) η ν r) u = lam * u := fun i ↦
    Quotient.inductionOn' i fun α ↦
      ⟨η * (α : K) ^ (Fintype.card F ^ (r + 1) - 1) + ν, fun u hu ↦
        eval_desarguesianGoodOre_on_desarguesianSubspace η ν r α hu⟩
  have htb := thm_TB (U := (⊤ : Submodule F K)) hr (by rwa [finrank_top]) hcard
    (fun _ ↦ le_top) (fun i ↦ (finrank_desarguesianSubspace E i).trans hE_dim)
    (fun u _ ↦ desarguesianSubspace_cover E u) (qDeg_desarguesianGoodOre hη ν r) hgood hk hrk
    (by rwa [finrank_top])
  simpa [finrank_top] using htb

/-- An Ore polynomial `g : OrePoly F K` is L-`E`-partially scattered of index `0` (in the sense of
Bartoli--Montanucci--Zini, `arXiv:2607.24295v1`, `paper.tex` lines 1591--1594) if
`g(y) / y = g(z) / z` implies `y / z ∈ E` for all nonzero `y, z ∈ K`. -/
def IsPartiallyScatteredZero (E : IntermediateField F K) (g : OrePoly F K) : Prop :=
  ∀ y z : K, y ≠ 0 → z ≠ 0 → oreEvalEnd g y / y = oreEvalEnd g z / z → y / z ∈ E

theorem isPartiallyScatteredZero_def (E : IntermediateField F K) (g : OrePoly F K) :
    IsPartiallyScatteredZero E g =
      (∀ y z : K, y ≠ 0 → z ≠ 0 → oreEvalEnd g y / y = oreEvalEnd g z / z → y / z ∈ E) := by rfl

@[simp] theorem isPartiallyScatteredZero_iff {E : IntermediateField F K} {g : OrePoly F K} :
    IsPartiallyScatteredZero E g ↔
      ∀ y z : K, y ≠ 0 → z ≠ 0 → oreEvalEnd g y / y = oreEvalEnd g z / z → y / z ∈ E := by rfl

/-- Any good `q`-polynomial of `q`-degree `r + 1` for the Desarguesian spread is
L-`q^{r+1}`-partially scattered of index `0` (`arXiv:2607.24295v1`, `paper.tex` lines
1591--1594). -/
theorem isPartiallyScatteredZero_of_good_desarguesian [FiniteDimensional F K] {r : ℕ}
    (hdvd : (r + 1) ∣ finrank F K) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : DesarguesianIndex (fixedSubfield F K (r + 1)),
      ∃ lam : K, ∀ u ∈ desarguesianSubspace (fixedSubfield F K (r + 1)) i,
        oreEvalEnd g u = lam * u) :
    IsPartiallyScatteredZero (fixedSubfield F K (r + 1)) g := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  set E := fixedSubfield F K (r + 1)
  let _ : Fintype (DesarguesianIndex E) := Fintype.ofFinite _
  have hE_dim : finrank F E = r + 1 := finrank_fixedSubfield (by omega) hdvd
  choose lam hlam using hgood
  have hcard : Fintype.card (DesarguesianIndex E) * (Fintype.card F ^ (r + 1) - 1) =
      Fintype.card F ^ finrank F (⊤ : Submodule F K) - 1 := by
    rw [finrank_top, ← hE_dim]; exact card_desarguesianIndex_mul E
  have hinj := (thm_TB_ker_and_distinct_eigenvalues (U := (⊤ : Submodule F K)) hcard
    (fun _ ↦ le_top) (fun i ↦ (finrank_desarguesianSubspace E i).trans hE_dim)
    (fun u _ ↦ desarguesianSubspace_cover E u) hg_deg hlam).2
  intro y z hy hz heq
  set α : Kˣ := Units.mk0 y hy; set β : Kˣ := Units.mk0 z hz
  have hy_mem : y ∈ desarguesianSubspace E (QuotientGroup.mk α) :=
    mem_desarguesianSubspace_mk_iff.mpr ⟨1, E.one_mem, by simp [α]⟩
  have hz_mem : z ∈ desarguesianSubspace E (QuotientGroup.mk β) :=
    mem_desarguesianSubspace_mk_iff.mpr ⟨1, E.one_mem, by simp [β]⟩
  have hly : oreEvalEnd g y / y = lam (QuotientGroup.mk α) := by
    rw [hlam _ y hy_mem, mul_div_cancel_right₀ _ hy]
  have hlz : oreEvalEnd g z / z = lam (QuotientGroup.mk β) := by
    rw [hlam _ z hz_mem, mul_div_cancel_right₀ _ hz]
  have hq : (QuotientGroup.mk α : DesarguesianIndex E) = QuotientGroup.mk β :=
    hinj (hly.symm.trans (heq.trans hlz))
  have hrel : β⁻¹ * α ∈ intermediateFieldUnitSubgroup E := by
    have := QuotientGroup.eq.mp hq.symm; exact this
  have hval : ((β⁻¹ * α : Kˣ) : K) = y / z := by simp [α, β, div_eq_inv_mul]
  exact hval ▸ hrel

private lemma pow_sub_one_dvd_pow_sub_one_iff {q a b : ℕ} (hq : 1 < q) :
    (q ^ a - 1) ∣ (q ^ b - 1) ↔ a ∣ b := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero]
    have hq_mod : q ^ b % (q ^ a - 1) = q ^ (b % a) % (q ^ a - 1) := by
      have hdiv_step : ∀ s : ℕ, (q ^ a) ^ s ≡ 1 [MOD (q ^ a - 1)] := fun s ↦ by
        have h1 : q ^ a ≡ 1 [MOD (q ^ a - 1)] := by
          rw [Nat.ModEq, show q ^ a = (q ^ a - 1) + 1 by
            have := Nat.one_le_pow a q hq.le; omega]
          simp
        simpa using h1.pow s
      have hb : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
      conv_lhs => rw [hb, pow_add, pow_mul]
      simpa [Nat.ModEq] using (hdiv_step (b / a)).mul_right (q ^ (b % a))
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [pow_zero, Nat.sub_self, zero_dvd_iff] at h
      have : b = 0 := by
        by_contra hb0; have := one_lt_pow₀ hq hb0; omega
      simp [this]
    · have hqa : 1 < q ^ a := one_lt_pow₀ hq ha0
      have h1 : q ^ b % (q ^ a - 1) = 1 % (q ^ a - 1) := by
        rcases h with ⟨t, ht⟩
        have := Nat.one_le_pow b q hq.le
        rw [show q ^ b = (q ^ a - 1) * t + 1 by omega, Nat.mul_add_mod]
      rw [h1] at hq_mod
      have hlt : q ^ (b % a) < q ^ a :=
        Nat.pow_lt_pow_right hq (Nat.mod_lt b (Nat.pos_of_ne_zero ha0))
      have hle : q ^ (b % a) - 1 < q ^ a - 1 := by omega
      have hdvd_rem : (q ^ a - 1) ∣ (q ^ (b % a) - 1) := by
        have hpos : 1 ≤ q ^ (b % a) := Nat.one_le_pow _ _ hq.le
        exact (Nat.modEq_iff_dvd' hpos).mp (show 1 ≡ q ^ (b % a) [MOD (q ^ a - 1)] from hq_mod)
      have hz : q ^ (b % a) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_rem hle
      by_contra hmod0; have := one_lt_pow₀ hq hmod0; omega
  · subst hk; rw [pow_mul]
    have hmul :
        ∀ n : ℕ, (q ^ a - 1) * (∑ j ∈ Finset.range n, (q ^ a) ^ j) = (q ^ a) ^ n - 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        have := Nat.one_le_pow a q hq.le
        have := Nat.one_le_pow n (q ^ a) this
        have hsub : (q ^ a - 1) * (q ^ a) ^ n = (q ^ a) ^ n * q ^ a - (q ^ a) ^ n := by
          rw [Nat.sub_mul, one_mul, mul_comm]
        have := Nat.le_mul_of_pos_right ((q ^ a) ^ n) (Nat.pow_pos (by omega : 0 < q) (n := a))
        omega
    exact ⟨_, (hmul k).symm⟩

/-- Exact characterization of L-`q^{r+1}`-partially scattered monomials `τ^t` of index `0` over
`K / F` (`arXiv:2607.24295v1`, `paper.tex` line 1596): when `(r + 1) ∣ dim_F K`,
`τ^t` is L-`q^{r+1}`-partially scattered of index `0` iff `gcd(t, dim_F K) ∣ (r + 1)`. In
particular, whenever `t ∣ (r + 1)` it is partially scattered, and when `t ∣ dim_F K` this holds iff
`t ∣ (r + 1)`. -/
theorem isPartiallyScatteredZero_X_pow_iff [FiniteDimensional F K] {r t : ℕ} :
    IsPartiallyScatteredZero (fixedSubfield F K (r + 1)) ((OreExtension.X : OrePoly F K) ^ t) ↔
      Nat.gcd t (finrank F K) ∣ (r + 1) := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  set q := Fintype.card F; set m := finrank F K; have hq : 1 < q := Fintype.one_lt_card
  have hcardU : Fintype.card Kˣ = q ^ m - 1 := by
    rw [Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := K)]
  have hiff_units : IsPartiallyScatteredZero (fixedSubfield F K (r + 1))
      ((OreExtension.X : OrePoly F K) ^ t) ↔
      ∀ w : Kˣ, w ^ (q ^ t - 1) = 1 → w ^ (q ^ (r + 1) - 1) = 1 := by
    rw [isPartiallyScatteredZero_iff]
    refine ⟨fun h w hw ↦ ?_, fun h y z hy hz heq ↦ ?_⟩
    · have hmem := h w 1 w.ne_zero one_ne_zero (by
        rw [oreEvalEnd_X_pow_apply, oreEvalEnd_X_pow_apply, one_pow, div_one,
          show (w : K) ^ (q ^ t) = (w : K) ^ (q ^ t - 1) * (w : K) by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t q hq.le)],
          mul_div_cancel_right₀ _ w.ne_zero, ← Units.val_pow_eq_pow_val, hw, Units.val_one])
      rw [div_one, mem_fixedSubfield_iff] at hmem
      exact Units.ext <| mul_right_cancel₀ w.ne_zero <| by
        calc ((w ^ (q ^ (r + 1) - 1) : Kˣ) : K) * (w : K)
            = (w : K) ^ (q ^ (r + 1)) := by
              rw [Units.val_pow_eq_pow_val, ← pow_succ,
                Nat.sub_add_cancel (Nat.one_le_pow (r + 1) q hq.le)]
          _ = (w : K) := hmem
          _ = ((1 : Kˣ) : K) * (w : K) := by simp
    · set w : Kˣ := Units.mk0 (y / z) (div_ne_zero hy hz)
      have hw : w ^ (q ^ t - 1) = 1 := Units.ext <| by
        have h1 : y ^ (q ^ t - 1) = z ^ (q ^ t - 1) := by
          rw [oreEvalEnd_X_pow_apply, oreEvalEnd_X_pow_apply,
            show y ^ (q ^ t) = y ^ (q ^ t - 1) * y by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t q hq.le)],
            show z ^ (q ^ t) = z ^ (q ^ t - 1) * z by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t q hq.le)],
            mul_div_cancel_right₀ _ hy, mul_div_cancel_right₀ _ hz] at heq
          exact heq
        simp only [Units.val_pow_eq_pow_val, Units.val_one, w, Units.val_mk0, div_pow]
        exact (div_eq_one_iff_eq (pow_ne_zero _ hz)).mpr h1
      have hres := congrArg Units.val (h w hw)
      rw [mem_fixedSubfield_iff, show (y / z) ^ (q ^ (r + 1)) =
        (y / z) ^ (q ^ (r + 1) - 1) * (y / z) by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow (r + 1) q hq.le)]]
      simpa [w] using congrArg (· * (y / z)) hres
  rw [hiff_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = q ^ m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  have hqm_gt : 1 < q ^ m := one_lt_pow₀ hq (Module.finrank_pos (R := F) (M := K)).ne'
  have hcyc : (∀ w : Kˣ, w ^ (q ^ t - 1) = 1 → w ^ (q ^ (r + 1) - 1) = 1) ↔
      Nat.gcd (q ^ t - 1) (q ^ m - 1) ∣ (q ^ (r + 1) - 1) := by
    set d := Nat.gcd (q ^ t - 1) (q ^ m - 1)
    have hdm_div : d ∣ (q ^ m - 1) := Nat.gcd_dvd_right _ _
    set e := (q ^ m - 1) / d
    have hed : e * d = q ^ m - 1 := Nat.div_mul_cancel hdm_div
    refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
    · have hge : (g ^ e) ^ (q ^ t - 1) = 1 := by
        rw [← pow_mul]; refine orderOf_dvd_iff_pow_eq_one.mp ?_; rw [hord_g, ← hed]
        exact mul_dvd_mul_left e (Nat.gcd_dvd_left _ _)
      have hgr := orderOf_dvd_iff_pow_eq_one.mpr (h (g ^ e) hge)
      have he_pos : 0 < e := Nat.pos_of_ne_zero fun he0 ↦ by
        rw [he0, zero_mul] at hed; omega
      rw [orderOf_pow, hord_g, show Nat.gcd (q ^ m - 1) e = e from
        Nat.gcd_eq_right ⟨d, by linarith⟩, show (q ^ m - 1) / e = d from by
          rw [← hed, Nat.mul_div_cancel_left d he_pos]] at hgr
      exact hgr
    · have hord_w : orderOf w ∣ d := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hw)
        (hcardU ▸ orderOf_dvd_card)
      exact orderOf_dvd_iff_pow_eq_one.mp (hord_w.trans h)
  rw [hcyc]
  have hgcd_eq : Nat.gcd (q ^ t - 1) (q ^ m - 1) = q ^ Nat.gcd t m - 1 := by
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd ((pow_sub_one_dvd_pow_sub_one_iff hq).mpr
      (Nat.gcd_dvd_left t m)) ((pow_sub_one_dvd_pow_sub_one_iff hq).mpr (Nat.gcd_dvd_right t m)))
    clear hcyc hiff_units hcardU hord_g hg g r hqm_gt
    suffices ∀ a b : ℕ, Nat.gcd (q ^ a - 1) (q ^ b - 1) ∣ (q ^ Nat.gcd a b - 1) from this t m
    intro a; induction a using Nat.strong_induction_on with | ind a ih =>
      intro b; rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have hmod : q ^ b ≡ q ^ (b % a) [MOD (q ^ a - 1)] := by
          have h1 : q ^ a ≡ 1 [MOD (q ^ a - 1)] := by
            rw [Nat.ModEq, show q ^ a = (q ^ a - 1) + 1 by
              have := Nat.one_le_pow a q hq.le; omega]
            simp
          have hb : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
          conv_lhs => rw [hb, pow_add, pow_mul]
          simpa [Nat.ModEq] using (h1.pow (b / a)).mul_right (q ^ (b % a))
        have hdvd_diff : Nat.gcd (q ^ a - 1) (q ^ b - 1) ∣ (q ^ (b % a) - 1) := by
          set g₀ := Nat.gcd (q ^ a - 1) (q ^ b - 1)
          have hg1 : g₀ ∣ (q ^ a - 1) := Nat.gcd_dvd_left _ _
          have hg2 : g₀ ∣ (q ^ b - 1) := Nat.gcd_dvd_right _ _
          have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq.le
          have hqr1 : 1 ≤ q ^ (b % a) := Nat.one_le_pow (b % a) q hq.le
          have hmod_g : q ^ b ≡ q ^ (b % a) [MOD g₀] := hmod.of_dvd hg1
          have hqb_mod : q ^ b ≡ 1 [MOD g₀] := (Nat.modEq_iff_dvd' hqb1).mpr hg2 |> Nat.ModEq.symm
          exact (Nat.modEq_iff_dvd' hqr1).mp (hqb_mod.symm.trans hmod_g)
        have hstep : Nat.gcd (q ^ a - 1) (q ^ b - 1) ∣
            Nat.gcd (q ^ (b % a) - 1) (q ^ a - 1) := Nat.dvd_gcd hdvd_diff (Nat.gcd_dvd_left _ _)
        rw [Nat.gcd_rec a b]
        exact hstep.trans (ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero ha0)) a)
  rw [hgcd_eq, pow_sub_one_dvd_pow_sub_one_iff hq]

/-- Sufficient condition: if `t ∣ (r + 1)`, then `τ^t` is L-`q^{r+1}`-partially scattered of
index `0`. -/
theorem isPartiallyScatteredZero_X_pow_of_dvd [FiniteDimensional F K] {r t : ℕ}
    (ht : t ∣ (r + 1)) :
    IsPartiallyScatteredZero (fixedSubfield F K (r + 1)) ((OreExtension.X : OrePoly F K) ^ t) :=
  (isPartiallyScatteredZero_X_pow_iff).mpr ((Nat.gcd_dvd_left t (finrank F K)).trans ht)

/-- When `t ∣ dim_F K`, `τ^t` is L-`q^{r+1}`-partially scattered of index `0` if and only if
`t ∣ (r + 1)`. -/
theorem isPartiallyScatteredZero_X_pow_iff_of_dvd [FiniteDimensional F K] {r t : ℕ}
    (htK : t ∣ finrank F K) :
    IsPartiallyScatteredZero (fixedSubfield F K (r + 1)) ((OreExtension.X : OrePoly F K) ^ t) ↔
      t ∣ (r + 1) := by
  rw [isPartiallyScatteredZero_X_pow_iff, Nat.gcd_eq_left htK]

/-- Complete classification of good `q`-polynomials of `q`-degree `r + 1` for the Desarguesian
spread when `2 * (r + 1) ≤ dim_F K` (`arXiv:2607.24295v1`, `paper.tex` lines 1584--1597):
they are precisely the binomials `η τ^{r+1} + ν · id` with `η ≠ 0`. -/
theorem good_desarguesian_iff [FiniteDimensional F K] {r : ℕ} (hr : 1 ≤ r)
    (hdvd : (r + 1) ∣ finrank F K) (h2r : 2 * (r + 1) ≤ finrank F K) {g : OrePoly F K} :
    (qDeg g = r + 1 ∧ ∀ i : DesarguesianIndex (fixedSubfield F K (r + 1)),
        ∃ lam : K, ∀ u ∈ desarguesianSubspace (fixedSubfield F K (r + 1)) i,
          oreEvalEnd g u = lam * u) ↔
      ∃ η ν : K, η ≠ 0 ∧ g = desarguesianGoodOre (F := F) η ν r := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  set E := fixedSubfield F K (r + 1)
  let _ : Fintype (DesarguesianIndex E) := Fintype.ofFinite _
  have hE_dim : finrank F E = r + 1 := finrank_fixedSubfield (by omega) hdvd
  have hcard : Fintype.card (DesarguesianIndex E) * (Fintype.card F ^ (r + 1) - 1) =
      Fintype.card F ^ finrank F (⊤ : Submodule F K) - 1 := by
    rw [finrank_top, ← hE_dim]; exact card_desarguesianIndex_mul E
  refine ⟨fun ⟨hg_deg, hgood⟩ ↦ ?_, fun ⟨η, ν, hη, hg⟩ ↦ ?_⟩
  · have hbin := eq_add_monomial_of_good_orePoly (U := (⊤ : Submodule F K)) hr
      (by rwa [finrank_top]) (by rwa [finrank_top]) hcard
      (fun u _ ↦ desarguesianSubspace_cover E u) hg_deg hgood
    have hη : OreExtension.coeff g (r + 1) ≠ 0 := fun h0 ↦ by
      have hg0 : g ≠ 0 := by rintro rfl; simp at hg_deg
      have hlc := mt OreExtension.leadingCoeff_eq_zero.mp hg0
      rw [OreExtension.leadingCoeff_def, ← qDeg_def, hg_deg] at hlc
      exact hlc h0
    exact ⟨OreExtension.coeff g (r + 1), OreExtension.coeff g 0, hη, hbin⟩
  · subst hg
    refine ⟨qDeg_desarguesianGoodOre hη ν r, fun i ↦ Quotient.inductionOn' i fun α ↦
      ⟨η * (α : K) ^ (Fintype.card F ^ (r + 1) - 1) + ν, fun u hu ↦
        eval_desarguesianGoodOre_on_desarguesianSubspace η ν r α hu⟩⟩

/-- Concrete non-vacuity instantiation of Theorem 6.6 and Example 6.9 on `GaloisField 2 4 / ZMod 2`
with `n = m = 4`, `r = 1`, `k = 2`, `g = τ^2`: produces an explicit optimal `1`-rank LRC of
`GaloisField 2 4`-dimension `2` and minimum rank distance `2`. -/
theorem nonvacuity_thm_TB :
    let C := tamoBargCode (F := ZMod 2) (K := GaloisField 2 4)
      (⊤ : Submodule (ZMod 2) (GaloisField 2 4))
      (desarguesianGoodOre (F := ZMod 2) (K := GaloisField 2 4) 1 0 1) 1 2
    finrank (GaloisField 2 4) (tamoBargCodeK (F := ZMod 2) (K := GaloisField 2 4)
      (⊤ : Submodule (ZMod 2) (GaloisField 2 4))
      (desarguesianGoodOre (F := ZMod 2) (K := GaloisField 2 4) 1 0 1) 1 2) = 2 ∧
      finrank (ZMod 2) C = 8 ∧
      minRankDist C = 2 ∧
      IsRankLRC C 1 ∧
      IsOptimalRankLRC C 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Module.finite_of_finite (ZMod 2) (M := GaloisField 2 4)
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have hdim : finrank (ZMod 2) (GaloisField 2 4) = 4 := by
    have hcard := GaloisField.card 2 4 (by omega)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 4),
      ZMod.card 2] at hcard
    exact Nat.pow_right_injective (by omega : 1 < 2) hcard
  have h := ex_desarguesian_tamoBarg (F := ZMod 2) (K := GaloisField 2 4) (r := 1) (k := 2)
    le_rfl (by rw [hdim]; decide) (one_ne_zero : (1 : GaloisField 2 4) ≠ 0) 0 (by omega)
    (by decide) (by rw [hdim]; decide)
  simpa [hdim] using h

end DesarguesianOre

/-! ### Remark 6.10: Direct-sum `F`-diagonalizable construction and failure of full rank locality -/

section DirectSumRemark

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma mul_C_mem_oreSubmoduleLt_local {r : ℕ} {f : OrePoly F K}
    (hf : f ∈ oreSubmoduleLt F K r) (a : K) : f * OreExtension.C a ∈ oreSubmoduleLt F K r := by
  by_cases hf0 : f = 0; · simp [hf0]
  · by_cases ha0 : a = 0; · simp [ha0]
    · refine mem_oreSubmoduleLt_iff.mpr (Or.inr ?_)
      have hca : (OreExtension.C a : OrePoly F K) ≠ 0 := fun h0 ↦ ha0 <| by
        have := congrArg (fun p ↦ OreExtension.coeff p 0) h0; simpa using this
      rw [qDeg_mul hf0 hca, qDeg_C, add_zero]
      exact (mem_oreSubmoduleLt_iff.mp hf).resolve_left hf0

omit [Fintype F] in
private lemma ker_puncture_le_of_finrank_eq {U' : Type*} [AddCommGroup U'] [Module F U']
    [FiniteDimensional F U'] [FiniteDimensional F K] {X Y : Submodule F U'} (hXY : X ≤ Y)
    {C : RankMetricCode F U' K}
    (heq : finrank F (subspacePuncture X C) = finrank F (subspacePuncture Y C)) :
    ∀ f ∈ C, f.comp X.subtype = 0 → f.comp Y.subtype = 0 := by
  let φX := (punctureHom (V := K) X.subtype).domRestrict C
  let φY := (punctureHom (V := K) Y.subtype).domRestrict C
  have hle : LinearMap.ker φY ≤ LinearMap.ker φX := fun ⟨f, _⟩ hf ↦ by
    rw [LinearMap.mem_ker] at hf ⊢
    ext ⟨x, hx⟩
    have hfx : f x = 0 := by simpa [φY, punctureHom_apply] using LinearMap.congr_fun hf ⟨x, hXY hx⟩
    simpa [φX, punctureHom_apply] using hfx
  have hdim_eq : finrank F (LinearMap.ker φX) = finrank F (LinearMap.ker φY) := by
    have hX := LinearMap.finrank_range_add_finrank_ker φX
    have hY := LinearMap.finrank_range_add_finrank_ker φY
    have hrX : LinearMap.range φX = subspacePuncture X C := by ext; simp [φX, subspacePuncture_def]
    have hrY : LinearMap.range φY = subspacePuncture Y C := by ext; simp [φY, subspacePuncture_def]
    rw [hrX] at hX; rw [hrY] at hY; omega
  have hker_eq : LinearMap.ker φY = LinearMap.ker φX :=
    Submodule.eq_of_le_of_finrank_eq hle hdim_eq.symm
  intro f hfC hfX
  have hfX' : φX ⟨f, hfC⟩ = 0 := by simpa [φX, punctureHom_apply] using hfX
  have hmem : (⟨f, hfC⟩ : C) ∈ LinearMap.ker φY := hker_eq.symm ▸ LinearMap.mem_ker.mpr hfX'
  simpa [φY, punctureHom_apply] using LinearMap.mem_ker.mp hmem

/-- Remark 6.10 positive part (`arXiv:2607.24295v1`, `paper.tex` lines 1601--1607): if `W ≤ U`
is an `(r + 1)`-dimensional eigenspace of `g` with eigenvalue `lam ∈ F` (the base field), then
`rankPuncture (W ↪ U) (tamoBargCode U g r k) = gabidulinCode W r`, and every nonzero `u ∈ W` has
rank locality `r` in `tamoBargCode U g r k`. -/
theorem rankPuncture_and_locality_of_base_eigenvalue [FiniteDimensional F K] {U W : Submodule F K}
    {g : OrePoly F K} {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hle : W ≤ U) (hW_dim : finrank F W = r + 1) {lam : F}
    (heig : ∀ u ∈ W, oreEvalEnd g u = algebraMap F K lam * u) :
    rankPuncture (Submodule.inclusion hle) (tamoBargCode U g r k) = gabidulinCode W r ∧
      ∀ u : U, u ≠ 0 → (u : K) ∈ W → HasRankLocality (tamoBargCode U g r k) r u := by
  have hpow : ∀ j : ℕ, ∀ u ∈ W, oreEvalEnd (g ^ j) u = algebraMap F K (lam ^ j) * u := by
    intro j; induction j with
    | zero => intro u _; simp
    | succ j ih =>
      intro u hu
      rw [pow_succ', oreEvalEnd_mul_apply, ih u hu, ← Algebra.smul_def, map_smul,
        heig u hu, Algebra.smul_def, ← mul_assoc, ← map_mul, pow_succ]
  have hpunc : rankPuncture (Submodule.inclusion hle) (tamoBargCode U g r k) =
      gabidulinCode W r := by
    rw [tamoBargCode_def, rankPuncture_inclusion_qPolyCode hle]
    refine le_antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
    · rcases mem_qPolyCode_iff.mp hφ with ⟨p, hp, rfl⟩
      obtain ⟨f, rfl⟩ := mem_tamoBargPolySpace_iff.mp hp
      refine mem_gabidulinCode_iff.mpr
        ⟨∑ j : Fin (k / r), (f j : OrePoly F K) * OreExtension.C (algebraMap F K (lam ^ (j : ℕ))),
          Submodule.sum_mem _ fun j _ ↦ mul_C_mem_oreSubmoduleLt_local (f j).2 _, ?_⟩
      ext u; simp only [oreRestrictToSubspace_apply, map_sum, LinearMap.sum_apply,
        oreEvalEnd_mul_apply, oreEvalEnd_C_apply, hpow _ u.1 u.2]
    · rcases mem_gabidulinCode_iff.mp hφ with ⟨f₀, hf₀, rfl⟩
      have hdiv : 1 ≤ k / r := Nat.div_pos (Nat.le_of_dvd hk hrk) (by omega)
      refine mem_qPolyCode_iff.mpr ⟨f₀, mem_tamoBargPolySpace_iff.mpr
        ⟨fun j ↦ if (j : ℕ) = 0 then ⟨f₀, hf₀⟩ else 0, ?_⟩, rfl⟩
      rw [Finset.sum_eq_single ⟨0, hdiv⟩ (fun j _ h ↦ by
        simp [show (j : ℕ) ≠ 0 from fun h' ↦ h (Fin.ext h')]) (by simp)]; simp
  refine ⟨hpunc, fun u hu0 huW ↦ ?_⟩
  let ι_W := Submodule.inclusion hle
  have hι_inj : Function.Injective ι_W := Submodule.inclusion_injective hle
  let Wu : Submodule F U := W.comap U.subtype
  have hrange : LinearMap.range ι_W = Wu := by
    ext ⟨x, hxU⟩; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hxW ↦ ⟨⟨x, hxW⟩, rfl⟩⟩
  let uW : Wu := ⟨u, huW⟩
  have huW0 : uW ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
  obtain ⟨SW, hc⟩ := Submodule.exists_isCompl (Submodule.span F {uW})
  let S : Submodule F U := SW.map Wu.subtype
  have hSW : S ≤ Wu := Submodule.map_subtype_le Wu SW
  have huS : u ∉ S := fun ⟨⟨x, hxW⟩, hxSW, hxu⟩ ↦ huW0 <| by
    have hmem : uW ∈ Submodule.span F {uW} ⊓ SW :=
      ⟨Submodule.subset_span rfl, (Subtype.ext (hxu : x = u) : (⟨x, hxW⟩ : Wu) = uW) ▸ hxSW⟩
    rwa [hc.disjoint.eq_bot, Submodule.mem_bot] at hmem
  have hWu_dim : finrank F Wu = r + 1 := by
    rw [← hrange, LinearMap.finrank_range_of_inj hι_inj, hW_dim]
  have hS_dim : finrank F S = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hc
    rw [finrank_span_singleton huW0, ← Submodule.finrank_map_subtype_eq Wu SW, hWu_dim] at h
    dsimp only [S]; omega
  let S_i : Submodule F W := S.comap ι_W
  have hinj_c : Function.Injective (ι_W ∘ₗ S_i.subtype) := hι_inj.comp S_i.injective_subtype
  have hrng_c : LinearMap.range (ι_W ∘ₗ S_i.subtype) = S := by
    ext x; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hx ↦ ⟨⟨⟨x.1, hSW hx⟩, hx⟩, rfl⟩⟩
  have hSi_dim : finrank F S_i = r := by
    have := LinearMap.finrank_range_of_inj hinj_c; rw [hrng_c, hS_dim] at this; exact this.symm
  have hdim_Wu : finrank F (subspacePuncture Wu (tamoBargCode U g r k)) =
      finrank F (gabidulinCode W r) := by
    have h1 := finrank_rankPuncture_eq_finrank_subspacePuncture hι_inj (tamoBargCode U g r k)
    rw [hrange] at h1; rw [← h1, hpunc]
  have hdim_S : finrank F (subspacePuncture S (tamoBargCode U g r k)) =
      finrank F (subspacePuncture S_i (gabidulinCode W r)) := by
    rw [← hrng_c, ← finrank_rankPuncture_eq_finrank_subspacePuncture hinj_c (tamoBargCode U g r k),
      rankPuncture_comp, hpunc, subspacePuncture_def]
  have hEq : finrank F (subspacePuncture S (tamoBargCode U g r k)) =
      finrank F (subspacePuncture Wu (tamoBargCode U g r k)) := by
    rw [hdim_S, hdim_Wu, (isInformationSpace_iff.mp
      (isInformationSpace_gabidulinCode hr (by rw [hW_dim]; omega) hSi_dim)).1]
  have hle1 := finrank_subspacePuncture_mono (le_sup_left : S ≤ S ⊔ Submodule.span F {u})
    (tamoBargCode U g r k)
  have hle2 := finrank_subspacePuncture_mono
    (sup_le hSW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW))) (tamoBargCode U g r k)
  exact hasRankLocality_iff.mpr ⟨S, hS_dim.le, isHelperSpace_iff.mpr ⟨huS, by omega⟩⟩

/-- General obstruction for Remark 6.10 (`arXiv:2607.24295v1`, `paper.tex` lines 1608--1609):
if `U = U₁ ⊔ U₂` is a direct sum of eigenspaces of `g` with distinct `F`-eigenvalues `lam₁ ≠ lam₂`,
and nonzero `u₁ ∈ U₁`, `u₂ ∈ U₂` satisfy `∀ α ∈ K, α u₁ ∈ U₁ → α u₂ ∈ U₂ → α ∈ F`, then
`u₁ + u₂` does not have rank locality `1` in `tamoBargCode U g 1 2`. -/
theorem not_hasRankLocality_directSum_tamoBarg [FiniteDimensional F K] {U U₁ U₂ : Submodule F K}
    {g : OrePoly F K} (hsup : U₁ ⊔ U₂ = U) {lam₁ lam₂ : F} (hlam_ne : lam₁ ≠ lam₂)
    (heig₁ : ∀ x ∈ U₁, oreEvalEnd g x = algebraMap F K lam₁ * x)
    (heig₂ : ∀ x ∈ U₂, oreEvalEnd g x = algebraMap F K lam₂ * x)
    {u₁ u₂ : K} (hu₁ : u₁ ∈ U₁) (hu₁0 : u₁ ≠ 0) (hu₂ : u₂ ∈ U₂)
    (hnostab : ∀ α : K, α * u₁ ∈ U₁ → α * u₂ ∈ U₂ → α ∈ Set.range (algebraMap F K)) :
    ¬ HasRankLocality (tamoBargCode U g 1 2) 1
        ⟨u₁ + u₂, hsup ▸ Submodule.add_mem_sup hu₁ hu₂⟩ := by
  set u : U := ⟨u₁ + u₂, hsup ▸ Submodule.add_mem_sup hu₁ hu₂⟩
  intro hloc
  obtain ⟨S, hS_dim, hhelp⟩ := hasRankLocality_iff.mp hloc
  obtain ⟨huS, hpunc_eq⟩ := isHelperSpace_iff.mp hhelp
  have hker := ker_puncture_le_of_finrank_eq (X := S) (Y := S ⊔ Submodule.span F {u})
    le_sup_left hpunc_eq
  have hcode : ∀ b₁ b₂ : K, ∃ f ∈ tamoBargCode U g 1 2,
      (∀ x : U, (x : K) ∈ U₁ → f x = b₁ * (x : K)) ∧
      (∀ x : U, (x : K) ∈ U₂ → f x = b₂ * (x : K)) := fun b₁ b₂ ↦ by
    set Δ : K := algebraMap F K (lam₁ - lam₂)
    have hΔ : Δ ≠ 0 := by
      simp only [Δ, ne_eq, map_eq_zero]; exact sub_ne_zero.mpr hlam_ne
    set a₁ : K := (b₁ - b₂) * Δ⁻¹
    set a₀ : K := b₁ - a₁ * algebraMap F K lam₁
    have h1 : a₀ + a₁ * algebraMap F K lam₁ = b₁ := by simp [a₀]
    have h2 : a₀ + a₁ * algebraMap F K lam₂ = b₂ := by
      have hsub : algebraMap F K lam₁ - algebraMap F K lam₂ = Δ := (map_sub _ _ _).symm
      calc a₀ + a₁ * algebraMap F K lam₂ = b₁ - a₁ * Δ := by rw [← hsub]; dsimp only [a₀]; ring
        _ = b₂ := by dsimp only [a₁]; rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]; ring
    set p : OrePoly F K := OreExtension.C a₀ + OreExtension.C a₁ * g
    have hp_mem : p ∈ tamoBargPolySpace g 1 2 := by
      refine mem_tamoBargPolySpace_iff.mpr
        ⟨fun j ↦ if (j : ℕ) = 0 then ⟨OreExtension.C a₀, mem_oreSubmoduleLt_iff.mpr (Or.inr
          (by simp))⟩ else ⟨OreExtension.C a₁, mem_oreSubmoduleLt_iff.mpr (Or.inr (by simp))⟩, ?_⟩
      rw [show (2 / 1 : ℕ) = 2 by rfl, Fin.sum_univ_two]; simp [p]
    refine ⟨oreRestrictToSubspace U p, ?_, fun x hx₁ ↦ ?_, fun x hx₂ ↦ ?_⟩
    · rw [tamoBargCode_def]; exact mem_qPolyCode_iff.mpr ⟨p, hp_mem, rfl⟩
    · simp only [oreRestrictToSubspace_apply, p, map_add, LinearMap.add_apply, oreEvalEnd_C_apply,
        oreEvalEnd_mul_apply, heig₁ x.1 hx₁]; linear_combination congrArg (· * (x : K)) h1
    · simp only [oreRestrictToSubspace_apply, p, map_add, LinearMap.add_apply, oreEvalEnd_C_apply,
        oreEvalEnd_mul_apply, heig₂ x.1 hx₂]; linear_combination congrArg (· * (x : K)) h2
  have hu_of_S : ∀ b₁ b₂ : K, (∀ s ∈ S, ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, (s : K) = x₁ + x₂ →
      b₁ * x₁ + b₂ * x₂ = 0) → b₁ * u₁ + b₂ * u₂ = 0 := fun b₁ b₂ hS0 ↦ by
    obtain ⟨f, hfC, hf₁, hf₂⟩ := hcode b₁ b₂
    have hfS : f.comp S.subtype = 0 := LinearMap.ext fun ⟨s, hsS⟩ ↦ by
      have hsU : (s : K) ∈ U₁ ⊔ U₂ := by rw [hsup]; exact s.2
      obtain ⟨x₁, hx₁, x₂, hx₂, hxs⟩ := Submodule.mem_sup.mp hsU
      let s₁ : U := ⟨x₁, hsup ▸ Submodule.mem_sup_left hx₁⟩
      let s₂ : U := ⟨x₂, hsup ▸ Submodule.mem_sup_right hx₂⟩
      have hss : s = s₁ + s₂ := Subtype.ext hxs.symm
      change f s = 0
      rw [hss, map_add, hf₁ s₁ hx₁, hf₂ s₂ hx₂]
      exact hS0 s hsS x₁ hx₁ x₂ hx₂ hxs.symm
    have hfu := LinearMap.congr_fun (hker f hfC hfS)
      ⟨u, Submodule.mem_sup_right (Submodule.subset_span rfl)⟩
    let u₁' : U := ⟨u₁, hsup ▸ Submodule.mem_sup_left hu₁⟩
    let u₂' : U := ⟨u₂, hsup ▸ Submodule.mem_sup_right hu₂⟩
    have huu : u = u₁' + u₂' := Subtype.ext rfl
    simpa [huu, map_add, hf₁ u₁' hu₁, hf₂ u₂' hu₂] using hfu
  have hdisj : Disjoint U₁ U₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ by
    have heq := (heig₁ x hx₁).symm.trans (heig₂ x hx₂)
    have hsub : algebraMap F K (lam₁ - lam₂) * x = 0 := by
      rw [map_sub, sub_mul]; exact sub_eq_zero.mpr heq
    exact (mul_eq_zero.mp hsub).resolve_left
      ((map_ne_zero (algebraMap F K)).mpr (sub_ne_zero.mpr hlam_ne))
  have huniq : ∀ {x₁ y₁ x₂ y₂ : K}, x₁ ∈ U₁ → y₁ ∈ U₁ → x₂ ∈ U₂ → y₂ ∈ U₂ →
      x₁ + x₂ = y₁ + y₂ → x₁ = y₁ ∧ x₂ = y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ heq
    have hmem : x₁ - y₁ ∈ U₁ ⊓ U₂ :=
      ⟨U₁.sub_mem hx₁ hy₁, (show x₁ - y₁ = y₂ - x₂ by linear_combination heq).symm ▸
        U₂.sub_mem hy₂ hx₂⟩
    rw [hdisj.eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact ⟨hmem, by linear_combination heq - hmem⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_dim with hS0 | hS1
  · have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS0
    have h10 := hu_of_S 1 0 fun s hs x₁ hx₁ x₂ hx₂ hxs ↦ by
      have hs_bot : s ∈ (⊥ : Submodule F U) := hbot ▸ hs
      rw [Submodule.mem_bot] at hs_bot
      have hs0 : (s : K) = 0 := congrArg Subtype.val hs_bot
      have ⟨hx₁0, _⟩ := huniq hx₁ U₁.zero_mem hx₂ U₂.zero_mem (by rw [← hxs, hs0, add_zero])
      simp [hx₁0]
    exact hu₁0 (by simpa using h10)
  · obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S) (fun hbot ↦ by
      rw [hbot, finrank_bot] at hS1; omega)
    have hS_eq : S = Submodule.span F {w} :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwS))
        (by rw [finrank_span_singleton hw0, hS1])).symm
    have hwU : (w : K) ∈ U₁ ⊔ U₂ := by rw [hsup]; exact w.2
    obtain ⟨w₁, hw₁, w₂, hw₂, hws⟩ := Submodule.mem_sup.mp hwU
    have hrel : w₂ * u₁ + (-w₁) * u₂ = 0 := hu_of_S w₂ (-w₁) fun s hs x₁ hx₁ x₂ hx₂ hxs ↦ by
      rw [hS_eq, Submodule.mem_span_singleton] at hs; obtain ⟨c, rfl⟩ := hs
      have hcw : ((c • w : U) : K) = c • w₁ + c • w₂ := by
        change c • (w : K) = c • w₁ + c • w₂; rw [← hws, smul_add]
      obtain ⟨rfl, rfl⟩ := huniq hx₁ (U₁.smul_mem c hw₁) hx₂ (U₂.smul_mem c hw₂)
        (hxs.symm.trans hcw)
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    set α : K := w₁ * u₁⁻¹
    have hα₁ : α * u₁ = w₁ := by simp [α, mul_assoc, inv_mul_cancel₀ hu₁0]
    have hα₂ : α * u₂ = w₂ := by
      have : w₁ * u₂ = w₂ * u₁ := by linear_combination -hrel
      calc α * u₂ = (w₁ * u₂) * u₁⁻¹ := by dsimp only [α]; ring
        _ = (w₂ * u₁) * u₁⁻¹ := by rw [this]
        _ = w₂ := by rw [mul_assoc, mul_inv_cancel₀ hu₁0, mul_one]
    obtain ⟨c, hc⟩ := hnostab α (hα₁.symm ▸ hw₁) (hα₂.symm ▸ hw₂)
    have hwc : w = c • u := Subtype.ext <| by
      change (w : K) = c • (u₁ + u₂)
      rw [← hws, ← hα₁, ← hα₂, ← hc, smul_add, Algebra.smul_def, Algebra.smul_def]
    have hc0 : c ≠ 0 := fun h0 ↦ hw0 (hwc.trans (by simp [h0]))
    exact huS (hS_eq ▸ Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [hwc, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]⟩)

/-- Concrete Remark 6.10 instantiation (`arXiv:2607.24295v1`, `paper.tex` lines 1601--1609,
`\label{eq:direct_sum}`): over `F = ZMod 2`, `K = GaloisField 2 4`, there exist `2`-dimensional
`F`-subspaces `U₁, U₂ ≤ K` with `U₁ ⊕ U₂ = K` (`U₁ ⊔ U₂ = ⊤`, `Disjoint U₁ U₂`) and a `q`-polynomial
`g` of `q`-degree `2` acting as `0` on `U₁` and `1` on `U₂`, such that every nonzero element of
`U₁` or `U₂` has rank locality `1` in `tamoBargCode ⊤ g 1 2`, yet `tamoBargCode ⊤ g 1 2` is not
`1`-rank locally recoverable. -/
theorem remark_directSum_not_isRankLRC :
    ∃ (U₁ U₂ : Submodule (ZMod 2) (GaloisField 2 4)) (g : OrePoly (ZMod 2) (GaloisField 2 4)),
      finrank (ZMod 2) U₁ = 2 ∧ finrank (ZMod 2) U₂ = 2 ∧
      U₁ ⊔ U₂ = ⊤ ∧ Disjoint U₁ U₂ ∧ qDeg g = 2 ∧
      (∀ u ∈ U₁, oreEvalEnd g u = 0) ∧ (∀ u ∈ U₂, oreEvalEnd g u = u) ∧
      (∀ u : (⊤ : Submodule (ZMod 2) (GaloisField 2 4)),
        u ≠ 0 → ((u : GaloisField 2 4) ∈ U₁ ∨ (u : GaloisField 2 4) ∈ U₂) →
          HasRankLocality (tamoBargCode (⊤ : Submodule (ZMod 2) (GaloisField 2 4)) g 1 2) 1 u) ∧
      ¬ IsRankLRC (tamoBargCode (⊤ : Submodule (ZMod 2) (GaloisField 2 4)) g 1 2) 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set K := GaloisField 2 4
  have := Module.finite_of_finite (ZMod 2) (M := K)
  let _ : Fintype K := Fintype.ofFinite K
  have htwo : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hadd_self : ∀ x : K, x + x = 0 := fun x ↦ by
    rw [show x + x = (2 : K) * x by ring, htwo, zero_mul]
  have hadd_sq : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    rw [add_sq, show 2 * x * y = (2 : K) * (x * y) by ring, htwo, zero_mul, add_zero]
  have hadd_four : ∀ x y : K, (x + y) ^ 4 = x ^ 4 + y ^ 4 := fun x y ↦ by
    calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
      _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [hadd_sq]
      _ = x ^ 4 + y ^ 4 := by rw [hadd_sq]; ring
  have hdimK : finrank (ZMod 2) K = 4 := by
    have hcard := GaloisField.card 2 4 (by omega)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := K),
      ZMod.card 2] at hcard
    exact Nat.pow_right_injective (by omega : 1 < 2) hcard
  have hpow16 : ∀ x : K, x ^ 16 = x := fun x ↦ by
    have hcard : Fintype.card K = 16 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card 2, hdimK]; norm_num
    simpa [hcard] using FiniteField.pow_card x
  set E := fixedSubfield (ZMod 2) K 2
  have := Module.finite_of_finite (ZMod 2) (M := E)
  let _ : Fintype E := Fintype.ofFinite E
  have hdimE : finrank (ZMod 2) E = 2 := finrank_fixedSubfield (by omega) (by rw [hdimK]; decide)
  have hcardE : Fintype.card E = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card 2, hdimE]; norm_num
  obtain ⟨γE, hγ0, hγ1⟩ : ∃ γ : E, (γ : K) ≠ 0 ∧ (γ : K) ≠ 1 := by
    by_contra! hall
    have hle : Fintype.card E ≤ ({(0 : K), (1 : K)} : Finset K).card := by
      have hinj : Function.Injective (fun x : E ↦ (x : K)) := Subtype.val_injective
      rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
      refine Finset.card_le_card fun y hy ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hx0 : (x : K) = 0
      · simp [hx0]
      · simp [hall x hx0]
    have h2 : ({(0 : K), (1 : K)} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  set γ : K := γE.1
  have hγ4 : γ ^ 4 = γ := by simpa [ZMod.card 2] using mem_fixedSubfield_iff.mp γE.2
  have hγ2 : γ ^ 2 = γ + 1 := by
    have hfac : γ * (γ + 1) * (γ ^ 2 + γ + 1) = 0 := by
      have hexp : γ * (γ + 1) * (γ ^ 2 + γ + 1) =
          (γ ^ 4 + γ) + (2 : K) * γ ^ 3 + (2 : K) * γ ^ 2 := by ring
      rw [hexp, htwo, zero_mul, zero_mul, add_zero, add_zero, hγ4, hadd_self]
    have hγ1' : γ + 1 ≠ 0 := fun h ↦ hγ1 (by linear_combination h - hadd_self 1)
    have hquad : γ ^ 2 + γ + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hγ0 hγ1')
    linear_combination hquad - hadd_self (γ + 1)
  set g : OrePoly (ZMod 2) K :=
    OreExtension.monomial 2 (1 : K) + OreExtension.monomial 1 (1 : K) + OreExtension.monomial 0 γ
  have hgev : ∀ x : K, oreEvalEnd g x = x ^ 4 + x ^ 2 + γ * x := fun x ↦ by
    simp [g, ZMod.card 2]
  have hg_deg : qDeg g = 2 := by
    refine le_antisymm ?_ ?_
    · refine (qDeg_add_le _ _).trans (max_le ((qDeg_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [qDeg_def (F := ZMod 2) (K := K)]; exact OreExtension.natDegree_monomial_le 2 1
      · rw [qDeg_def (F := ZMod 2) (K := K)]
        exact (OreExtension.natDegree_monomial_le 1 1).trans (by omega)
      · rw [qDeg_def (F := ZMod 2) (K := K)]
        exact (OreExtension.natDegree_monomial_le 0 γ).trans (Nat.zero_le 2)
    · rw [qDeg_def (F := ZMod 2) (K := K)]
      refine OreExtension.le_natDegree_of_ne_zero ?_
      dsimp only [g]; rw [OreExtension.coeff_add, OreExtension.coeff_add,
        OreExtension.coeff_monomial, OreExtension.coeff_monomial, OreExtension.coeff_monomial]
      simp
  have hg_idem : ∀ x : K, oreEvalEnd g (oreEvalEnd g x) = oreEvalEnd g x := fun x ↦ by
    rw [hgev, hgev, hadd_four, hadd_four, hadd_sq, hadd_sq, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      ← pow_mul, ← pow_mul, hpow16, hγ4, hγ2]
    have h8 : x ^ (4 * 2) + x ^ (2 * 4) = 0 := hadd_self (x ^ 8)
    have h4 : γ * x ^ 4 + γ * x ^ 4 = 0 := hadd_self _
    have h2 : γ * x ^ 2 + γ * x ^ 2 = 0 := hadd_self _
    have h1 : x + x = 0 := hadd_self _
    linear_combination h8 + h4 + h2 + h1 + x * hγ2
  set U₁ : Submodule (ZMod 2) K := LinearMap.ker (oreEvalEnd g)
  set U₂ : Submodule (ZMod 2) K := LinearMap.ker (oreEvalEnd (g - 1))
  have heig₁ : ∀ u ∈ U₁, oreEvalEnd g u = 0 := fun u hu ↦ LinearMap.mem_ker.mp hu
  have heig₂ : ∀ u ∈ U₂, oreEvalEnd g u = u := fun u hu ↦ by
    have h := LinearMap.mem_ker.mp hu
    simp only [map_sub, LinearMap.sub_apply, map_one, one_apply_eq_self, sub_eq_zero] at h
    exact h
  have hsup : U₁ ⊔ U₂ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have h1 : x - oreEvalEnd g x ∈ U₁ := by
      rw [LinearMap.mem_ker, map_sub, hg_idem, sub_self]
    have h2 : oreEvalEnd g x ∈ U₂ := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, map_one, one_apply_eq_self, hg_idem,
        sub_self]
    simpa [sub_add_cancel] using Submodule.add_mem_sup h1 h2
  have hdisj : Disjoint U₁ U₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦
    (heig₂ x hx₂).symm.trans (heig₁ x hx₁)
  have hU₁_le : finrank (ZMod 2) U₁ ≤ 2 := by
    have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, qDeg_zero] at hg_deg; omega
    exact (finrank_ker_oreEvalEnd_le_qDeg hg0).trans hg_deg.le
  have hU₂_le : finrank (ZMod 2) U₂ ≤ 2 := by
    have hg1_deg : qDeg (g - 1) = 2 := by
      refine le_antisymm ((qDeg_add_le g (-1)).trans (max_le hg_deg.le (by simp))) ?_
      rw [qDeg_def (F := ZMod 2) (K := K)]
      refine OreExtension.le_natDegree_of_ne_zero ?_
      rw [OreExtension.coeff_sub, ← OreExtension.C_one, OreExtension.coeff_C,
        ite_eq_right_iff.mpr (by omega), sub_zero]
      dsimp only [g]; rw [OreExtension.coeff_add, OreExtension.coeff_add,
        OreExtension.coeff_monomial, OreExtension.coeff_monomial, OreExtension.coeff_monomial]
      simp
    have hg10 : g - 1 ≠ 0 := fun h0 ↦ by rw [h0, qDeg_zero] at hg1_deg; omega
    exact (finrank_ker_oreEvalEnd_le_qDeg hg10).trans hg1_deg.le
  have hsum_dim : finrank (ZMod 2) U₁ + finrank (ZMod 2) U₂ = 4 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hdimK] at h
    exact h.symm
  have hdimU₁ : finrank (ZMod 2) U₁ = 2 := by omega
  have hdimU₂ : finrank (ZMod 2) U₂ = 2 := by omega
  have hloc₁ := (rankPuncture_and_locality_of_base_eigenvalue (U := (⊤ : Submodule (ZMod 2) K))
    (W := U₁) (g := g) (r := 1) (k := 2) le_rfl (by omega) (by decide) le_top hdimU₁ (lam := 0)
    fun u hu ↦ by simp [heig₁ u hu]).2
  have hloc₂ := (rankPuncture_and_locality_of_base_eigenvalue (U := (⊤ : Submodule (ZMod 2) K))
    (W := U₂) (g := g) (r := 1) (k := 2) le_rfl (by omega) (by decide) le_top hdimU₂ (lam := 1)
    fun u hu ↦ by simp [heig₂ u hu]).2
  refine ⟨U₁, U₂, g, hdimU₁, hdimU₂, hsup, hdisj, hg_deg, heig₁, heig₂,
    fun u hu0 hmem ↦ hmem.elim (hloc₁ u hu0) (hloc₂ u hu0), fun hlrc ↦ ?_⟩
  obtain ⟨u₁, hu₁, hu₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U₁) (fun hbot ↦ by
    rw [hbot, finrank_bot] at hdimU₁; omega)
  have := Module.finite_of_finite (ZMod 2) (M := U₂)
  let _ : Fintype U₂ := Fintype.ofFinite U₂
  have hcardU₂ : Fintype.card U₂ = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U₂), ZMod.card 2, hdimU₂]; norm_num
  obtain ⟨u₂E, hu₂0, hu₂_ne⟩ : ∃ u₂ : U₂, (u₂ : K) ≠ 0 ∧ (u₂ : K) ≠ γ * u₁ := by
    by_contra! hall
    have hle : Fintype.card U₂ ≤ ({(0 : K), γ * u₁} : Finset K).card := by
      have hinj : Function.Injective (fun x : U₂ ↦ (x : K)) := Subtype.val_injective
      rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
      refine Finset.card_le_card fun y hy ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hx0 : (x : K) = 0
      · simp [hx0]
      · simp [hall x hx0]
    have h2 : ({(0 : K), γ * u₁} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  set u₂ : K := u₂E.1; have hu₂ : u₂ ∈ U₂ := u₂E.2
  have hnostab : ∀ α : K, α * u₁ ∈ U₁ → α * u₂ ∈ U₂ → α ∈ Set.range (algebraMap (ZMod 2) K) := by
    intro α hα₁ hα₂
    by_cases hαsq : α ^ 2 = α
    · rcases mul_eq_zero.mp (show α * (α - 1) = 0 by linear_combination hαsq) with rfl | h1
      · exact ⟨0, map_zero _⟩
      · exact ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h1).symm⟩
    · exfalso
      have hα_ne : α ^ 4 + α ^ 2 ≠ 0 := by
        have hsq : (α ^ 2 + α) ^ 2 = α ^ 4 + α ^ 2 := by rw [hadd_sq, ← pow_mul]
        intro h0; rw [← hsq, sq_eq_zero_iff] at h0
        exact hαsq (by linear_combination h0 - hadd_self α)
      have heq1 : (α ^ 4 + α ^ 2) * u₁ = γ * (α ^ 4 + α) := by
        have hA := heig₁ u₁ hu₁; have hB := heig₁ (α * u₁) hα₁
        rw [hgev] at hA hB
        have hcomb : ((α ^ 4 + α ^ 2) * u₁ + γ * (α ^ 4 + α)) * u₁ = 0 := by
          have := hadd_self (α ^ 4 * u₁ ^ 4)
          linear_combination hB + α ^ 4 * hA - this
        have hlin := (mul_eq_zero.mp hcomb).resolve_right hu₁0
        linear_combination hlin - hadd_self (γ * (α ^ 4 + α))
      have heq2 : (α ^ 4 + α ^ 2) * u₂ = (γ + 1) * (α ^ 4 + α) := by
        have hA := heig₂ u₂ hu₂; have hB := heig₂ (α * u₂) hα₂
        rw [hgev] at hA hB
        have hcomb : ((α ^ 4 + α ^ 2) * u₂ + (γ + 1) * (α ^ 4 + α)) * u₂ = 0 := by
          have := hadd_self (α ^ 4 * u₂ ^ 4)
          have hA' : u₂ ^ 4 + u₂ ^ 2 + (γ + 1) * u₂ = 0 := by
            linear_combination hA + hadd_self u₂
          have hB' : (α * u₂) ^ 4 + (α * u₂) ^ 2 + (γ + 1) * (α * u₂) = 0 := by
            linear_combination hB + hadd_self (α * u₂)
          linear_combination hB' + α ^ 4 * hA' - this
        have hlin := (mul_eq_zero.mp hcomb).resolve_right hu₂0
        linear_combination hlin - hadd_self ((γ + 1) * (α ^ 4 + α))
      have hmul : (α ^ 4 + α ^ 2) * u₂ = (α ^ 4 + α ^ 2) * (γ * u₁) := by
        calc (α ^ 4 + α ^ 2) * u₂ = (γ + 1) * (α ^ 4 + α) := heq2
          _ = γ ^ 2 * (α ^ 4 + α) := by rw [hγ2]
          _ = γ * (γ * (α ^ 4 + α)) := by ring
          _ = γ * ((α ^ 4 + α ^ 2) * u₁) := by rw [← heq1]
          _ = (α ^ 4 + α ^ 2) * (γ * u₁) := by ring
      exact hu₂_ne (mul_left_cancel₀ hα_ne hmul)
  have hu_ne : (⟨u₁ + u₂, Submodule.mem_top⟩ : (⊤ : Submodule (ZMod 2) K)) ≠ 0 := fun h ↦ by
    have h0 : u₁ + u₂ = 0 := congrArg Subtype.val h
    have hmem : u₁ ∈ U₁ ⊓ U₂ :=
      ⟨hu₁, (show u₁ = -u₂ by linear_combination h0).symm ▸ U₂.neg_mem hu₂⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hmem; exact hu₁0 hmem
  exact not_hasRankLocality_directSum_tamoBarg (U := (⊤ : Submodule (ZMod 2) K)) hsup
    (zero_ne_one : (0 : ZMod 2) ≠ 1) (fun x hx ↦ by simp [heig₁ x hx])
    (fun x hx ↦ by simp [heig₂ x hx]) hu₁ hu₁0 hu₂ hnostab
    ((isRankLRC_iff.mp hlrc) ⟨u₁ + u₂, Submodule.mem_top⟩ hu_ne)

end DirectSumRemark

end Papers.arxiv_2607_24295
