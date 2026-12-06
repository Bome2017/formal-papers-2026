module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kantor, "MUBs from bent
   functions", arXiv:2605.17594, https://arxiv.org/abs/2605.17594. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17594.OddChar

/-!
# Real MUB Cardinality Bound and Nonexistence of Modulo-$2$ Mubent Sets

Formalization of the characteristic-$2$ obstruction at the end of Section 2 (lines 568–571) of
William M. Kantor's preprint *"MUBs from bent functions"* (`arXiv:2605.17594v1`), proved under
standard Lean axioms:

- Any family $\mathcal{B}$ of pairwise mutually unbiased real orthonormal bases in
  $\ell^2(\alpha, \mathbb{R})$ ($N = |\alpha| \ge 2$) satisfies $2 |\mathcal{B}| \le N + 2$
  (`real_mub_two_mul_ncard_le`), proved via linear independence of centered rank-one real
  symmetric projectors $u u^{\mathsf{T}} - N^{-1} I_N$ in the $((N - 1)(N + 2) / 2)$-dimensional
  space of traceless symmetric matrices.
- Specializing to $\alpha = (\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z})$ ($n \ge 1$) with
  $\zeta = -1$, any set $S$ of functions $\mathbb{Z}_2^n \to \mathbb{Z}_2$ whose pairwise
  differences are bent modulo $2$ produces $|S| + 1$ pairwise mutually unbiased real orthonormal
  bases in $\mathbb{R}^{2^n}$ of size at most $2^{n-1} + 1$
  (`pairwise_areRealMutuallyUnbiased_realMUBCollection`), hence satisfies $|S| \le 2^{n-1}$
  (`ncard_le_two_pow_pred_of_pairwise_isBentModP_two`).
- Consequently, for every $n \ge 1$, no mubent set $\beth$ of functions
  $\mathbb{Z}_2^n \to \mathbb{Z}_2$ exists (`not_isMubentSetModP_two`).

## Main declarations

* `Papers.arxiv_2605_17594.IsRealOrthonormalBasisSet`,
  `Papers.arxiv_2605_17594.AreRealMutuallyUnbiased`: real orthonormal basis sets and mutual
  unbiasedness in `EuclideanSpace ℝ α`.
* `Papers.arxiv_2605_17594.real_mub_two_mul_ncard_le`: $2 |\mathcal{B}| \le |\alpha| + 2$ for
  pairwise mutually unbiased real orthonormal bases when $|\alpha| \ge 2$.
* `Papers.arxiv_2605_17594.realStdMUBBasis`, `Papers.arxiv_2605_17594.realBentVec`,
  `Papers.arxiv_2605_17594.realBentBasis`, `Papers.arxiv_2605_17594.realMUBCollection`,
  `Papers.arxiv_2605_17594.pairwise_areRealMutuallyUnbiased_realMUBCollection`: real MUBs in
  $\mathbb{R}^{2^n}$ from pairwise-bent Boolean functions via $\zeta = -1$.
* `Papers.arxiv_2605_17594.ncard_le_two_pow_pred_of_pairwise_isBentModP_two`,
  `Papers.arxiv_2605_17594.not_isMubentSetModP_two`: $|S| \le 2^{n-1}$ and nonexistence of
  modulo-$2$ mubent sets for $n \ge 1$.

## Source correspondence

Corresponds to Section 2, lines 568–571 of `arXiv:2605.17594v1`.

## Formalization Notes

- Positive dimension (`hn : 1 ≤ n`, so $N = 2^n \ge 2$) is assumed explicitly in
  `pairwise_areRealMutuallyUnbiased_realMUBCollection`,
  `ncard_le_two_pow_pred_of_pairwise_isBentModP_two`, and `not_isMubentSetModP_two` (implicitly
  assumed in the preprint so that $2^{n-1}$ is an integer and $\{0\}$ is not a vacuous $n = 0$
  modulo-$2$ mubent set).
-/

public section

namespace Papers.arxiv_2605_17594

open scoped InnerProductSpace Matrix

/-- A subset $M \subseteq \ell^2(\alpha, \mathbb{R})$ is a real orthonormal basis set if its
elements form an $\mathbb{R}$-orthonormal family and span $\ell^2(\alpha, \mathbb{R})$. -/
@[nolint defsWithUnderscore]
def IsRealOrthonormalBasisSet (α : Type*) [Fintype α]
    (M : Set (EuclideanSpace ℝ α)) : Prop :=
  Orthonormal ℝ ((↑) : M → EuclideanSpace ℝ α) ∧ Submodule.span ℝ M = ⊤

/-- Definitional expansion of `IsRealOrthonormalBasisSet`. -/
lemma isRealOrthonormalBasisSet_def (α : Type*) [Fintype α]
    (M : Set (EuclideanSpace ℝ α)) :
    IsRealOrthonormalBasisSet α M =
      (Orthonormal ℝ ((↑) : M → EuclideanSpace ℝ α) ∧ Submodule.span ℝ M = ⊤) := by
  rfl

/-- Unfolding characterization of `IsRealOrthonormalBasisSet`. -/
@[simp, grind =]
lemma isRealOrthonormalBasisSet_iff (α : Type*) [Fintype α]
    (M : Set (EuclideanSpace ℝ α)) :
    IsRealOrthonormalBasisSet α M ↔
      Orthonormal ℝ ((↑) : M → EuclideanSpace ℝ α) ∧ Submodule.span ℝ M = ⊤ := by
  rfl

/-- Two subsets $M_1, M_2 \subseteq \ell^2(\alpha, \mathbb{R})$ are real mutually unbiased bases
if $|\alpha| > 0$, both are real orthonormal basis sets, and
$|\langle u, v \rangle_{\mathbb{R}}| = (\sqrt{|\alpha|})^{-1}$ for all $u \in M_1$ and $v \in M_2$.
-/
@[nolint defsWithUnderscore]
def AreRealMutuallyUnbiased (α : Type*) [Fintype α]
    (M₁ M₂ : Set (EuclideanSpace ℝ α)) : Prop :=
  0 < Fintype.card α ∧ IsRealOrthonormalBasisSet α M₁ ∧ IsRealOrthonormalBasisSet α M₂ ∧
    ∀ u ∈ M₁, ∀ v ∈ M₂, |⟪u, v⟫_ℝ| = (Real.sqrt (Fintype.card α))⁻¹

/-- Definitional expansion of `AreRealMutuallyUnbiased`. -/
lemma areRealMutuallyUnbiased_def (α : Type*) [Fintype α]
    (M₁ M₂ : Set (EuclideanSpace ℝ α)) :
    AreRealMutuallyUnbiased α M₁ M₂ =
      (0 < Fintype.card α ∧ IsRealOrthonormalBasisSet α M₁ ∧ IsRealOrthonormalBasisSet α M₂ ∧
        ∀ u ∈ M₁, ∀ v ∈ M₂, |⟪u, v⟫_ℝ| = (Real.sqrt (Fintype.card α))⁻¹) := by
  rfl

/-- Unfolding characterization of `AreRealMutuallyUnbiased`. -/
@[simp, grind =]
lemma areRealMutuallyUnbiased_iff (α : Type*) [Fintype α]
    (M₁ M₂ : Set (EuclideanSpace ℝ α)) :
    AreRealMutuallyUnbiased α M₁ M₂ ↔
      0 < Fintype.card α ∧ IsRealOrthonormalBasisSet α M₁ ∧ IsRealOrthonormalBasisSet α M₂ ∧
        ∀ u ∈ M₁, ∀ v ∈ M₂, |⟪u, v⟫_ℝ| = (Real.sqrt (Fintype.card α))⁻¹ := by
  rfl

private lemma two_mul_card_lt_le {N : ℕ} :
    2 * Fintype.card {pq : Fin N × Fin N // pq.1 < pq.2} ≤ N * (N - 1) := by
  let sLt : Finset (Fin N × Fin N) := Finset.univ.filter fun pq ↦ pq.1 < pq.2
  let sGt : Finset (Fin N × Fin N) := Finset.univ.filter fun pq ↦ pq.2 < pq.1
  let sNe : Finset (Fin N × Fin N) := Finset.univ.filter fun pq ↦ ¬ pq.1 = pq.2
  let sEq : Finset (Fin N × Fin N) := Finset.univ.filter fun pq ↦ pq.1 = pq.2
  have hcardLt : Fintype.card {pq : Fin N × Fin N // pq.1 < pq.2} = sLt.card :=
    Fintype.card_of_subtype sLt fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hswap : sLt.card = sGt.card := by
    refine Finset.card_bij (fun pq _ ↦ pq.swap) ?_ ?_ ?_
    · intro pq hpq
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hpq ⊢
      exact hpq
    · intro pq₁ _ pq₂ _ h
      exact Prod.swap_injective h
    · intro pq hpq
      refine ⟨pq.swap, ?_, Prod.swap_swap pq⟩
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hpq ⊢
      exact hpq
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro pq h₁ h₂
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact lt_asymm h₁ h₂
  have hsub : sLt ∪ sGt ⊆ sNe := by
    intro pq hpq
    simp only [Finset.mem_union, sLt, sGt, sNe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hpq ⊢
    rcases hpq with h | h
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hEqCard : sEq.card = N := by
    refine (Finset.card_bij (fun (i : Fin N) (_ : i ∈ Finset.univ) ↦ (i, i)) ?_ ?_ ?_).symm.trans
      (Finset.card_fin N)
    · intro i _; simp [sEq]
    · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
    · intro pq hpq
      simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      exact ⟨pq.1, Finset.mem_univ _, Prod.ext rfl hpq⟩
  have hpart : sEq.card + sNe.card = N * N := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N × Fin N))) (fun pq ↦ pq.1 = pq.2)
    simpa [sEq, sNe, Fintype.card_fin] using h
  have hle : 2 * sLt.card ≤ sNe.card := by
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, ← hswap] at hu
    omega
  rw [hcardLt]
  rcases N with _ | m
  · rw [hEqCard] at hpart
    omega
  · simp only [Nat.add_sub_cancel]
    nlinarith

private lemma real_mub_finset_card_le {α : Type*} [Fintype α] (hN : 2 ≤ Fintype.card α)
    {F : Finset (Set (EuclideanSpace ℝ α))}
    (hbasis : ∀ M ∈ F, IsRealOrthonormalBasisSet α M)
    (hpair : (F : Set (Set (EuclideanSpace ℝ α))).Pairwise (AreRealMutuallyUnbiased α)) :
    2 * F.card ≤ Fintype.card α + 2 := by
  classical
  set N := Fintype.card α
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let σ : Fin N ≃ α := (Fintype.equivFin α).symm
  have hex_b : ∀ M : F, ∃ b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ α),
      Set.range b = M.1 := fun M ↦ by
    obtain ⟨horth, hspan⟩ := hbasis M.1 M.2
    have hfin : M.1.Finite := horth.linearIndependent.setFinite
    have : Fintype M.1 := hfin.fintype
    let b₀ : OrthonormalBasis M.1 ℝ (EuclideanSpace ℝ α) :=
      OrthonormalBasis.mk horth (by simpa only [Subtype.range_coe] using hspan.ge)
    have hcard : Fintype.card M.1 = N := by
      have hc := Module.finrank_eq_card_basis b₀.toBasis
      rw [finrank_euclideanSpace] at hc
      exact hc.symm
    let e : M.1 ≃ Fin N := Fintype.equivFinOfCardEq hcard
    refine ⟨b₀.reindex e, ?_⟩
    rw [OrthonormalBasis.coe_reindex, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    simp [b₀]
  choose b hb using hex_b
  let u : F × Fin (N - 1) → EuclideanSpace ℝ α :=
    fun x ↦ b x.1 ⟨x.2.1, by omega⟩
  let v : F × Fin (N - 1) → Fin N → ℝ := fun x p ↦ (u x).ofLp (σ p)
  have hv_inner : ∀ x y : F × Fin (N - 1),
      (∑ p : Fin N, v x p * v y p) = ⟪u x, u y⟫_ℝ := fun x y ↦ by
    rw [PiLp.inner_apply]
    refine Fintype.sum_equiv σ (fun p ↦ v x p * v y p) (fun a ↦ ⟪(u x).ofLp a, (u y).ofLp a⟫_ℝ)
      fun p ↦ ?_
    simp [v, mul_comm]
  have hv_norm : ∀ x : F × Fin (N - 1), (∑ p : Fin N, v x p * v x p) = 1 := fun x ↦ by
    rw [hv_inner, real_inner_self_eq_norm_sq, (b x.1).orthonormal.1 _, one_pow]
  let P : F × Fin (N - 1) → Matrix (Fin N) (Fin N) ℝ :=
    fun x ↦ Matrix.of fun p q ↦ v x p * v x q - if p = q then (N : ℝ)⁻¹ else 0
  let Upper := {pq : Fin N × Fin N // pq.1 < pq.2}
  let proj : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (Upper ⊕ Fin (N - 1) → ℝ) :=
    { toFun := fun X ↦ Sum.elim (fun pq ↦ X pq.1.1 pq.1.2)
        (fun i ↦ X ⟨i.1, by omega⟩ ⟨i.1, by omega⟩)
      map_add' := fun X Y ↦ by ext s; cases s <;> rfl
      map_smul' := fun r X ↦ by ext s; cases s <;> rfl }
  have hli : LinearIndependent ℝ (fun x : F × Fin (N - 1) ↦ proj (P x)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x₀
    set X : Matrix (Fin N) (Fin N) ℝ := ∑ x : F × Fin (N - 1), c x • P x
    have hXproj : proj X = 0 := by
      rw [show X = ∑ x : F × Fin (N - 1), c x • P x from rfl, map_sum]
      simpa only [map_smul] using hc
    have hXsymm : ∀ p q : Fin N, X p q = X q p := fun p q ↦ by
      simp only [X, Matrix.sum_apply, Matrix.smul_apply, P, Matrix.of_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hqp : q ≠ p := Ne.symm hpq
        simp [hpq, hqp, mul_comm]
    have hXtrace : (∑ p : Fin N, X p p) = 0 := by
      simp only [X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      have htr : (∑ p : Fin N, P x p p) = 0 := by
        simp only [P, Matrix.of_apply, ↓reduceIte, Finset.sum_sub_distrib, hv_norm x,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_inv_cancel₀ hN_ne, sub_self]
      rw [htr, mul_zero]
    have hXzero : X = 0 := by
      ext p q
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · exact congr_fun hXproj (Sum.inl ⟨(p, q), hpq⟩)
      · by_cases hp : p.1 < N - 1
        · exact congr_fun hXproj (Sum.inr ⟨p.1, hp⟩)
        · let pLast : Fin N := ⟨N - 1, by omega⟩
          have hp_eq : p = pLast := Fin.ext (by change p.1 = N - 1; have := p.2; omega)
          rw [hp_eq]
          have hrest : ∑ q ∈ Finset.univ.erase pLast, X q q = 0 := by
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hq_ne : q ≠ pLast := (Finset.mem_erase.mp hq).1
            have hq_lt : q.1 < N - 1 := by
              have := q.2
              have hval : q.1 ≠ N - 1 := fun hv ↦ hq_ne (Fin.ext hv)
              omega
            exact congr_fun hXproj (Sum.inr ⟨q.1, hq_lt⟩)
          have hsplit := Finset.add_sum_erase Finset.univ (fun q : Fin N ↦ X q q)
            (Finset.mem_univ pLast)
          rw [hrest, add_zero, hXtrace] at hsplit
          simpa using hsplit
      · rw [hXsymm]
        exact congr_fun hXproj (Sum.inl ⟨(q, p), hqp⟩)
    let frob : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ → ℝ :=
      fun A B ↦ ∑ p : Fin N, ∑ q : Fin N, A p q * B p q
    have hfrob_P : ∀ x y : F × Fin (N - 1),
        frob (P x) (P y) = ⟪u x, u y⟫_ℝ ^ 2 - (N : ℝ)⁻¹ := fun x y ↦ by
      have hexp : ∀ p q : Fin N,
          P x p q * P y p q =
            (v x p * v y p) * (v x q * v y q) -
              (if p = q then (N : ℝ)⁻¹ * (v x p * v x q + v y p * v y q - (N : ℝ)⁻¹) else 0) :=
        fun p q ↦ by
          by_cases hpq : p = q
          · subst hpq; simp only [P, Matrix.of_apply, ↓reduceIte]; ring
          · simp only [P, Matrix.of_apply, hpq, ↓reduceIte, sub_zero]; ring
      simp only [frob, hexp, Finset.sum_sub_distrib]
      have h1 : (∑ p : Fin N, ∑ q : Fin N, (v x p * v y p) * (v x q * v y q)) =
          ⟪u x, u y⟫_ℝ ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hv_inner, sq]
      have h2 : (∑ p : Fin N, ∑ q : Fin N,
          if p = q then (N : ℝ)⁻¹ * (v x p * v x q + v y p * v y q - (N : ℝ)⁻¹) else 0) =
          (N : ℝ)⁻¹ := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, hv_norm, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_ne]
        ring
      rw [h1, h2]
    have hfrob_orth : ∀ (x : F × Fin (N - 1)) (M₀ : F) (r₀ : Fin (N - 1)),
        x.1 ≠ M₀ → frob (P x) (P (M₀, r₀)) = 0 := fun x M₀ r₀ hne ↦ by
      rw [hfrob_P]
      have hMne : x.1.1 ≠ M₀.1 := fun h ↦ hne (Subtype.ext h)
      have hmub := hpair x.1.2 M₀.2 hMne
      rw [areRealMutuallyUnbiased_iff] at hmub
      have hmem₁ : u x ∈ x.1.1 := by
        rw [← hb x.1]; exact ⟨⟨x.2.1, by omega⟩, rfl⟩
      have hmem₂ : u (M₀, r₀) ∈ M₀.1 := by
        rw [← hb M₀]; exact ⟨⟨r₀.1, by omega⟩, rfl⟩
      have habs : |⟪u x, u (M₀, r₀)⟫_ℝ| = (Real.sqrt N)⁻¹ := hmub.2.2.2 _ hmem₁ _ hmem₂
      have hsq : ⟪u x, u (M₀, r₀)⟫_ℝ ^ 2 = (N : ℝ)⁻¹ := by
        rw [← sq_abs, habs, inv_pow, Real.sq_sqrt hN_pos.le]
      rw [hsq, sub_self]
    have hfrob_same : ∀ (M₀ : F) (r r₀ : Fin (N - 1)),
        frob (P (M₀, r)) (P (M₀, r₀)) = (if r = r₀ then 1 else 0) - (N : ℝ)⁻¹ :=
      fun M₀ r r₀ ↦ by
        rw [hfrob_P]
        have horth := (b M₀).orthonormal
        rw [orthonormal_iff_ite] at horth
        have hin := horth ⟨r.1, by omega⟩ ⟨r₀.1, by omega⟩
        have hiff : (⟨r.1, by omega⟩ : Fin N) = ⟨r₀.1, by omega⟩ ↔ r = r₀ := by
          constructor
          · intro h; exact Fin.ext (Fin.mk.inj h)
          · intro h; rw [h]
        simp only [u, hin, hiff]
        by_cases hrr : r = r₀ <;> simp [hrr]
    have heq_row : ∀ r₀ : Fin (N - 1),
        c (x₀.1, r₀) = (N : ℝ)⁻¹ * ∑ r : Fin (N - 1), c (x₀.1, r) := fun r₀ ↦ by
      have h0 : frob X (P (x₀.1, r₀)) = 0 := by
        rw [hXzero]; simp [frob]
      have hexpX : frob X (P (x₀.1, r₀)) =
          ∑ x : F × Fin (N - 1), c x * frob (P x) (P (x₀.1, r₀)) := by
        dsimp only [frob, X]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
        have hswap1 : (∑ p : Fin N, ∑ q : Fin N, ∑ x : F × Fin (N - 1),
            c x * P x p q * P (x₀.1, r₀) p q) =
            ∑ p : Fin N, ∑ x : F × Fin (N - 1), ∑ q : Fin N,
              c x * P x p q * P (x₀.1, r₀) p q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hexpX, Fintype.sum_prod_type] at h0
      have hsplitM : (∑ M : F, ∑ r : Fin (N - 1), c (M, r) * frob (P (M, r)) (P (x₀.1, r₀))) =
          ∑ r : Fin (N - 1), c (x₀.1, r) * frob (P (x₀.1, r)) (P (x₀.1, r₀)) := by
        refine Finset.sum_eq_single x₀.1 (fun M _ hM ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hfrob_orth (M, r) x₀.1 r₀ hM, mul_zero]
      rw [hsplitM] at h0
      have hterm : ∀ r : Fin (N - 1),
          c (x₀.1, r) * frob (P (x₀.1, r)) (P (x₀.1, r₀)) =
            (if r = r₀ then c (x₀.1, r) else 0) - c (x₀.1, r) * (N : ℝ)⁻¹ := fun r ↦ by
        rw [hfrob_same]
        by_cases hrr : r = r₀
        · simp [hrr]; ring
        · simp [hrr]
      simp_rw [hterm] at h0
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul] at h0
      linarith
    set S : ℝ := ∑ r : Fin (N - 1), c (x₀.1, r)
    have hS : S = ((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * S) := by
      calc S = ∑ r₀ : Fin (N - 1), c (x₀.1, r₀) := rfl
        _ = ∑ _r₀ : Fin (N - 1), ((N : ℝ)⁻¹ * S) := Finset.sum_congr rfl fun r₀ _ ↦ heq_row r₀
        _ = ((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * S) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS0 : S = 0 := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcast] at hS
      have hmulN := congrArg (fun t : ℝ ↦ (N : ℝ) * t) hS
      have hsimp : (N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ)⁻¹ * S)) = ((N : ℝ) - 1) * S := by
        field_simp [hN_ne]
      linarith
    rcases x₀ with ⟨M₀, r₀⟩
    simpa [S, hS0] using heq_row r₀
  have hdim := hli.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe] at hdim
  have hup : 2 * Fintype.card Upper ≤ N * (N - 1) := two_mul_card_lt_le
  have h2dim : 2 * (F.card * (N - 1)) ≤ (N + 2) * (N - 1) := by
    calc 2 * (F.card * (N - 1))
        ≤ 2 * (Fintype.card Upper + (N - 1)) := by omega
      _ = 2 * Fintype.card Upper + 2 * (N - 1) := by ring
      _ ≤ N * (N - 1) + 2 * (N - 1) := by omega
      _ = (N + 2) * (N - 1) := by ring
  have hNm1 : 0 < N - 1 := by omega
  have h2dim' : (2 * F.card) * (N - 1) ≤ (N + 2) * (N - 1) := by
    simpa only [mul_assoc] using h2dim
  exact Nat.le_of_mul_le_mul_right h2dim' hNm1

/-- **Real MUB cardinality upper bound**: in $\ell^2(\alpha, \mathbb{R})$ of dimension
$N = |\alpha| \ge 2$, any family $\mathcal{B}$ of pairwise mutually unbiased real orthonormal bases
is finite and satisfies $2 |\mathcal{B}| \le N + 2$ (equivalently $|\mathcal{B}| \le N / 2 + 1$).
-/
theorem real_mub_two_mul_ncard_le {α : Type*} [Fintype α] (hN : 2 ≤ Fintype.card α)
    {ℬ : Set (Set (EuclideanSpace ℝ α))}
    (hbasis : ∀ M ∈ ℬ, IsRealOrthonormalBasisSet α M)
    (hpair : ℬ.Pairwise (AreRealMutuallyUnbiased α)) :
    ℬ.Finite ∧ 2 * ℬ.ncard ≤ Fintype.card α + 2 := by
  have hfin : ℬ.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card α + 3)
    have hbound := real_mub_finset_card_le hN (fun M hM ↦ hbasis M (hFsub hM))
      (hpair.mono hFsub)
    omega
  refine ⟨hfin, ?_⟩
  let F : Finset (Set (EuclideanSpace ℝ α)) := hfin.toFinset
  have hcoe : (F : Set (Set (EuclideanSpace ℝ α))) = ℬ := Set.Finite.coe_toFinset hfin
  have hcard : ℬ.ncard = F.card := by
    rw [← hcoe, Set.ncard_coe_finset]
  rw [hcard]
  exact real_mub_finset_card_le hN (fun M hM ↦ hbasis M (hfin.mem_toFinset.mp hM))
    (by rwa [hcoe])

/-- Standard computational basis $\{e_a \mid a \in \mathbb{Z}_2^n\}$ of
`EuclideanSpace ℝ (Fin n → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def realStdMUBBasis (n : ℕ) : Set (EuclideanSpace ℝ (Fin n → ZMod 2)) :=
  Set.range fun a : Fin n → ZMod 2 ↦ EuclideanSpace.single a (1 : ℝ)

/-- Definitional expansion of `realStdMUBBasis`. -/
lemma realStdMUBBasis_def (n : ℕ) :
    realStdMUBBasis n = Set.range fun a : Fin n → ZMod 2 ↦ EuclideanSpace.single a (1 : ℝ) := by
  rfl

/-- Real bent-function vector $\sum_{v \in \mathbb{Z}_2^n} (-1)^{a \cdot v + B(v)} e_v$ in
`EuclideanSpace ℝ (Fin n → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def realBentVec (n : ℕ) (a : Fin n → ZMod 2)
    (B : (Fin n → ZMod 2) → ZMod 2) : EuclideanSpace ℝ (Fin n → ZMod 2) :=
  ∑ v : Fin n → ZMod 2,
    ((-1 : ℝ) ^ (dotProduct a v + B v).val) • EuclideanSpace.single v (1 : ℝ)

/-- Definitional expansion of `realBentVec`. -/
lemma realBentVec_def (n : ℕ) (a : Fin n → ZMod 2) (B : (Fin n → ZMod 2) → ZMod 2) :
    realBentVec n a B =
      ∑ v : Fin n → ZMod 2,
        ((-1 : ℝ) ^ (dotProduct a v + B v).val) • EuclideanSpace.single v (1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `realBentVec`. -/
@[simp, grind =]
lemma realBentVec_apply (n : ℕ) (a : Fin n → ZMod 2)
    (B : (Fin n → ZMod 2) → ZMod 2) (v : Fin n → ZMod 2) :
    (realBentVec n a B).ofLp v = (-1 : ℝ) ^ (dotProduct a v + B v).val := by
  classical
  have h1 : (realBentVec n a B).ofLp v =
      ⟪EuclideanSpace.single v (1 : ℝ), realBentVec n a B⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [h1, realBentVec_def, inner_sum, Finset.sum_eq_single v]
  · simp [EuclideanSpace.inner_single_left]
  · intro w _ hw
    rw [inner_smul_right, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
      PiLp.single_apply, ite_eq_right (fun h ↦ hw h.symm), mul_zero]
  · intro h
    exact (h (Finset.mem_univ v)).elim

/-- Normalized real basis $\{2^{-n/2} \mathrm{realBentVec}(a, B) \mid a \in \mathbb{Z}_2^n\}$ in
`EuclideanSpace ℝ (Fin n → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def realBentBasis (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 2) :
    Set (EuclideanSpace ℝ (Fin n → ZMod 2)) :=
  Set.range fun a : Fin n → ZMod 2 ↦ (Real.sqrt (2 ^ n : ℕ))⁻¹ • realBentVec n a B

/-- Definitional expansion of `realBentBasis`. -/
lemma realBentBasis_def (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 2) :
    realBentBasis n B =
      Set.range fun a : Fin n → ZMod 2 ↦ (Real.sqrt (2 ^ n : ℕ))⁻¹ • realBentVec n a B := by
  rfl

/-- Real MUB collection $\{\mathfrak{M}_\infty^{\mathbb{R}}\} \cup \{\mathfrak{M}_B^{\mathbb{R}}
\mid B \in S\}$ in `EuclideanSpace ℝ (Fin n → ZMod 2)` obtained using $\zeta = -1$. -/
@[nolint defsWithUnderscore]
noncomputable def realMUBCollection (n : ℕ) (S : Set ((Fin n → ZMod 2) → ZMod 2)) :
    Set (Set (EuclideanSpace ℝ (Fin n → ZMod 2))) :=
  insert (realStdMUBBasis n) (realBentBasis n '' S)

/-- Definitional expansion of `realMUBCollection`. -/
lemma realMUBCollection_def (n : ℕ) (S : Set ((Fin n → ZMod 2) → ZMod 2)) :
    realMUBCollection n S = insert (realStdMUBBasis n) (realBentBasis n '' S) := by
  rfl

private lemma hζ_neg_one : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl
    norm_num at hl

private lemma inner_realBentVec_cast (n : ℕ) (a a' : Fin n → ZMod 2)
    (B B' : (Fin n → ZMod 2) → ZMod 2) :
    (⟪realBentVec n a B, realBentVec n a' B'⟫_ℝ : ℂ) =
      ⟪oddBentVec 2 n (-1 : ℂ) a B, oddBentVec 2 n (-1 : ℂ) a' B'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, realBentVec_apply, oddBentVec_apply]
  push_cast
  rw [map_pow, map_neg, map_one, mul_comm]

/-- Any set $S$ of functions $\mathbb{Z}_2^n \to \mathbb{Z}_2$ ($n \ge 1$) whose pairwise
differences are bent modulo $2$ produces $|S| + 1$ pairwise mutually unbiased real orthonormal
bases in `EuclideanSpace ℝ (Fin n → ZMod 2)` (with size at most $2^{n-1} + 1$). -/
theorem pairwise_areRealMutuallyUnbiased_realMUBCollection {n : ℕ} (hn : 1 ≤ n)
    {S : Set ((Fin n → ZMod 2) → ZMod 2)}
    (hS : S.Pairwise (fun B₁ B₂ ↦ IsBentModP 2 n (B₁ - B₂))) :
    (∀ M ∈ realMUBCollection n S, IsRealOrthonormalBasisSet (Fin n → ZMod 2) M) ∧
      (realMUBCollection n S).Pairwise (AreRealMutuallyUnbiased (Fin n → ZMod 2)) ∧
      (realMUBCollection n S).ncard = S.ncard + 1 ∧
      (realMUBCollection n S).ncard ≤ 2 ^ (n - 1) + 1 := by
  classical
  have hcardV : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hN2 : 2 ≤ Fintype.card (Fin n → ZMod 2) := by
    rw [hcardV]
    exact (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hstd : IsRealOrthonormalBasisSet (Fin n → ZMod 2) (realStdMUBBasis n) := by
    have hfn : (fun a : Fin n → ZMod 2 ↦ EuclideanSpace.single a (1 : ℝ)) =
        EuclideanSpace.basisFun (Fin n → ZMod 2) ℝ :=
      funext fun a ↦ (EuclideanSpace.basisFun_apply (Fin n → ZMod 2) ℝ a).symm
    rw [isRealOrthonormalBasisSet_iff, realStdMUBBasis_def, hfn]
    refine ⟨(EuclideanSpace.basisFun (Fin n → ZMod 2) ℝ).orthonormal.toSubtypeRange, ?_⟩
    rw [← (EuclideanSpace.basisFun (Fin n → ZMod 2) ℝ).coe_toBasis]
    exact (EuclideanSpace.basisFun (Fin n → ZMod 2) ℝ).toBasis.span_eq
  have hbentBasis : ∀ B : (Fin n → ZMod 2) → ZMod 2,
      IsRealOrthonormalBasisSet (Fin n → ZMod 2) (realBentBasis n B) := fun B ↦ by
    let s : ℝ := (Real.sqrt (2 ^ n : ℕ))⁻¹
    let f : (Fin n → ZMod 2) → EuclideanSpace ℝ (Fin n → ZMod 2) :=
      fun a ↦ s • realBentVec n a B
    have hpow_pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have hs_mul : s * s = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpow_pos.le]
    have horth : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro a a'
      rw [real_inner_smul_left, real_inner_smul_right]
      have hsame : ⟪realBentVec n a B, realBentVec n a' B⟫_ℝ =
          if a = a' then ((2 ^ n : ℕ) : ℝ) else 0 := by
        have hc := inner_realBentVec_cast n a a' B B
        rw [inner_oddBentVec_same hζ_neg_one] at hc
        by_cases ha : a = a'
        · subst ha; simp only [↓reduceIte] at hc ⊢; exact_mod_cast hc
        · simp only [ha, ↓reduceIte] at hc ⊢; exact_mod_cast hc
      rw [hsame]
      by_cases ha : a = a'
      · subst ha
        simp only [↓reduceIte, ← mul_assoc, hs_mul, inv_mul_cancel₀ hpow_pos.ne']
      · simp [ha]
    rw [isRealOrthonormalBasisSet_iff]
    exact ⟨horth.toSubtypeRange, horth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (finrank_euclideanSpace.symm)⟩
  have hmub_std : ∀ B : (Fin n → ZMod 2) → ZMod 2,
      AreRealMutuallyUnbiased (Fin n → ZMod 2) (realStdMUBBasis n) (realBentBasis n B) :=
    fun B ↦ by
      rw [areRealMutuallyUnbiased_iff]
      refine ⟨by omega, hstd, hbentBasis B, ?_⟩
      rintro _ ⟨v, rfl⟩ _ ⟨a, rfl⟩
      rw [real_inner_smul_right, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
        realBentVec_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        abs_pow, abs_neg, abs_one, one_pow, mul_one, hcardV]
  have hmub_pair : ∀ {B₁ B₂ : (Fin n → ZMod 2) → ZMod 2}, IsBentModP 2 n (B₂ - B₁) →
      AreRealMutuallyUnbiased (Fin n → ZMod 2) (realBentBasis n B₁) (realBentBasis n B₂) := by
    intro B₁ B₂ hB
    rw [areRealMutuallyUnbiased_iff]
    refine ⟨by omega, hbentBasis B₁, hbentBasis B₂, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    rw [real_inner_smul_left, real_inner_smul_right]
    have hnormC : ‖⟪oddBentVec 2 n (-1) a B₁, oddBentVec 2 n (-1) a' B₂⟫_ℂ‖ ^ 2 = (2 ^ n : ℝ) :=
      norm_sq_inner_oddBentVec_eq (by decide) hζ_neg_one a a' hB
    rw [← inner_realBentVec_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnormC
    have hpow_pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have habs_inner : |⟪realBentVec n a B₁, realBentVec n a' B₂⟫_ℝ| = Real.sqrt (2 ^ n : ℕ) := by
      have hsq : |⟪realBentVec n a B₁, realBentVec n a' B₂⟫_ℝ| ^ 2 =
          (Real.sqrt (2 ^ n : ℕ)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hpow_pos.le]
        exact_mod_cast hnormC
      exact (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), habs_inner,
      hcardV, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpow_pos), mul_one]
  have hno_self : ∀ M : Set (EuclideanSpace ℝ (Fin n → ZMod 2)),
      ¬ AreRealMutuallyUnbiased (Fin n → ZMod 2) M M := fun M hM ↦ by
    rw [areRealMutuallyUnbiased_iff] at hM
    obtain ⟨horth, hspan⟩ := (isRealOrthonormalBasisSet_iff _ _).mp hM.2.1
    have hne : M.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Submodule.span_empty] at hspan
      have hmem : EuclideanSpace.single (0 : Fin n → ZMod 2) (1 : ℝ) ∈
          (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n → ZMod 2))) :=
        hspan ▸ Submodule.mem_top
      have h0 : EuclideanSpace.single (0 : Fin n → ZMod 2) (1 : ℝ) = 0 :=
        (Submodule.mem_bot ℝ).mp hmem
      have h1 := congrArg
        (fun w : EuclideanSpace ℝ (Fin n → ZMod 2) ↦ ⟪EuclideanSpace.single 0 1, w⟫_ℝ) h0
      simp at h1
    obtain ⟨u, hu⟩ := hne
    have hu1 : |⟪u, u⟫_ℝ| = 1 := by
      rw [real_inner_self_eq_norm_sq, horth.norm_eq_one ⟨u, hu⟩]; norm_num
    have humub := hM.2.2.2 u hu u hu
    have hsqrt1 : Real.sqrt (Fintype.card (Fin n → ZMod 2)) = 1 :=
      inv_eq_one.mp (humub.symm.trans hu1)
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt1
    rw [Real.sq_sqrt (Nat.cast_nonneg _), one_pow] at hsq
    have h1 : Fintype.card (Fin n → ZMod 2) = 1 := by exact_mod_cast hsq
    omega
  have hbasis_all : ∀ M ∈ realMUBCollection n S, IsRealOrthonormalBasisSet (Fin n → ZMod 2) M := by
    rintro M (rfl | ⟨B, _, rfl⟩)
    · exact hstd
    · exact hbentBasis B
  have hpair_all : (realMUBCollection n S).Pairwise
      (AreRealMutuallyUnbiased (Fin n → ZMod 2)) := by
    rintro M₁ (rfl | ⟨B₁, hB₁, rfl⟩) M₂ (rfl | ⟨B₂, hB₂, rfl⟩) hne
    · exact (hne rfl).elim
    · exact hmub_std B₂
    · have hm := hmub_std B₁
      rw [areRealMutuallyUnbiased_iff] at hm ⊢
      exact ⟨hm.1, hm.2.2.1, hm.2.1, fun u hu v hv ↦ by
        rw [real_inner_comm]; exact hm.2.2.2 v hv u hu⟩
    · have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (realBentBasis n) h)
      exact hmub_pair (hS hB₂ hB₁ hBne.symm)
  have hinj : Set.InjOn (realBentBasis n) S := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hm := hmub_pair (hS hB₂ hB₁ (Ne.symm hne))
    rw [heq] at hm
    exact hno_self _ hm
  have hnotMem : realStdMUBBasis n ∉ realBentBasis n '' S := by
    rintro ⟨B, _, heq⟩
    have hm := hmub_std B
    rw [heq] at hm
    exact hno_self _ hm
  have hcard_coll : (realMUBCollection n S).ncard = S.ncard + 1 := by
    rw [realMUBCollection_def, Set.ncard_insert_of_notMem hnotMem ((Set.toFinite S).image _),
      hinj.ncard_image]
  have hbound := (real_mub_two_mul_ncard_le hN2 hbasis_all hpair_all).2
  rw [hcardV] at hbound
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  exact ⟨hbasis_all, hpair_all, hcard_coll, by omega⟩

/-- **Characteristic-$2$ pairwise-bent size bound**: for any $n \ge 1$, a set $S$ of functions
$\mathbb{Z}_2^n \to \mathbb{Z}_2$ whose pairwise differences are bent modulo $2$ has cardinality
at most $2^{n - 1}$. -/
theorem ncard_le_two_pow_pred_of_pairwise_isBentModP_two {n : ℕ} (hn : 1 ≤ n)
    {S : Set ((Fin n → ZMod 2) → ZMod 2)}
    (hS : S.Pairwise (fun B₁ B₂ ↦ IsBentModP 2 n (B₁ - B₂))) :
    S.ncard ≤ 2 ^ (n - 1) := by
  obtain ⟨_, _, hcard, hle⟩ := pairwise_areRealMutuallyUnbiased_realMUBCollection hn hS
  omega

/-- **Nonexistence of modulo-$2$ mubent sets**: for every $n \ge 1$, there is no mubent set
$\beth$ of functions $\mathbb{Z}_2^n \to \mathbb{Z}_2$. -/
theorem not_isMubentSetModP_two {n : ℕ} (hn : 1 ≤ n)
    (beth : Set ((Fin n → ZMod 2) → ZMod 2)) :
    ¬ IsMubentSetModP 2 n beth := by
  intro hbeth
  rw [isMubentSetModP_iff] at hbeth
  have hle := ncard_le_two_pow_pred_of_pairwise_isBentModP_two hn hbeth.2
  have hcard := hbeth.1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end Papers.arxiv_2605_17594
