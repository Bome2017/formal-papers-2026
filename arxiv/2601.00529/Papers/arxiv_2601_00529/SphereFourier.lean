module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewoong Cheong, Hunseok Kang, Jinbeom Kim,
   "The Mattila-Sjölin problem for the k-distance over a finite field", arXiv:2601.00529,
   https://arxiv.org/abs/2601.00529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00529.Prelims

/-!
# Fourier Transform of the $k$-Norm Sphere

This module formalizes Section 3 of Cheong–Kang–Kim, *"The Mattila-Sjölin problem
for the $k$-distance over a finite field"* (`arXiv:2601.00529v1`), establishing:

1. Coordinate-zero level-set partitions (`disjoint_coordZeroSlice`,
   `biUnion_coordZeroSlice_eq_univ`).
2. The level-set quadratic exponential sum evaluation for both `s ≠ 0` and
   `s = 0`.
3. The explicit decomposition of the Fourier transform `vecFourier e (kSphereIndicator k t) m` into
   `sphereTermA` and `sphereTermB` for `t ≠ 0`.
4. Concrete errata counterexamples demonstrating why `t ≠ 0` is required in  and why
   replacing $\mathcal{G}_1$ by $\mathcal{G}(\eta, \chi)$ is required when using a general
   nontrivial additive character $\chi$.

## Main declarations

- `Papers.arxiv_2601_00529.disjoint_coordZeroSlice`,
  `Papers.arxiv_2601_00529.biUnion_coordZeroSlice_eq_univ`: partition of `Fin d → F` into
  level sets `coordZeroSlice d α`.
- `Papers.arxiv_2601_00529.sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero`,
  `Papers.arxiv_2601_00529.sum_coordZeroSlice_addChar_neg_dotProduct`,
  `Papers.arxiv_2601_00529.sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct`:
  level-set character sum formula.
- `Papers.arxiv_2601_00529.sphereTermA`, `Papers.arxiv_2601_00529.sphereTermB`: oscillatory
  and zero-frequency terms $A(m, t)$ and $B(m)$ in the sphere Fourier transform.
- `Papers.arxiv_2601_00529.vecFourier_kSphereIndicator`: exact Fourier transform formula for
  $S_k^t$ when `t ≠ 0` and `k ≤ d`.
- `Papers.arxiv_2601_00529.prop_FSF_false_at_zero`,
  `Papers.arxiv_2601_00529.lem3_1_false_arbitrary_char_vs_stdChar`: compiled-source discrepancies
  witnesses.

## Source correspondence

- `20260101_MS_k-distance_Arxiv.tex` (`arXiv:2601.00529v1`):
  - , :
    `sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero`,
    `sum_coordZeroSlice_addChar_neg_dotProduct`,
    `sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct`.
  - : `sphereTermA`, `sphereTermB`, `vecFourier_kSphereIndicator`.

## Formalization Notes

- Proposition  omits the hypothesis $t \neq 0$, although its proof explicitly uses
  $t \neq 0$ to cancel the $\alpha \ge k$ tail (`prop_FSF_false_at_zero` disproves the formula at
  $t = 0$ over $\mathbb{F}_3$, $d = 2$, $k = 1$, $m = 0$).
- Lemma  and Proposition  write $\mathcal{G}_1$ instead of
  $\mathcal{G}(\eta, \chi)$ after switching from $\chi_1$ to an arbitrary nontrivial additive
  character $\chi$ (`lem3_1_false_arbitrary_char_vs_stdChar` disproves the unadjusted
  $\mathcal{G}_1$ formula for $\chi = \chi_2$ over $\mathbb{F}_3$).
-/

public section

namespace Papers.arxiv_2601_00529

open PaperLib.FiniteFieldDistance Finset

/-! ### Level-set partitions and coordinate-slice product factorization -/

section LevelSetSums

variable {F : Type*} {d : ℕ}

/-- Distinct zero-count level sets `coordZeroSlice d α` and `coordZeroSlice d β` are disjoint. -/
theorem disjoint_coordZeroSlice [Zero F] [Fintype F] [DecidableEq F] {α β : ℕ} (hαβ : α ≠ β) :
    Disjoint (coordZeroSlice (F := F) d α) (coordZeroSlice d β) := by
  rw [Finset.disjoint_left]
  intro x hα hβ
  rw [mem_coordZeroSlice_iff] at hα hβ
  exact hαβ (hα.symm.trans hβ)

/-- `Fin d → F` is partitioned by `coordZeroSlice d α` for `α ∈ Finset.range (d + 1)`. -/
theorem biUnion_coordZeroSlice_eq_univ [Zero F] [Fintype F] [DecidableEq F] :
    (Finset.range (d + 1)).biUnion (coordZeroSlice (F := F) d) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_coordZeroSlice_iff, Finset.mem_univ,
    iff_true]
  exact ⟨zeroCount x, Nat.lt_succ_of_le (zeroCount_le x), rfl⟩

/-- Factorization of `∑ x ∈ coordSlice I, e (s * quadNormSq x - m ⬝ᵥ x)` as a product over
`i ∈ I`. -/
theorem sum_coordSlice_addChar_mul_quadNormSq_sub_dotProduct [Field F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (I : Finset (Fin d)) (s : F) (m : Fin d → F) :
    ∑ x ∈ coordSlice (F := F) I, e (s * quadNormSq x - m ⬝ᵥ x) =
      ∏ i ∈ I, ((∑ u : F, e (s * u ^ 2 - m i * u)) - 1) := by
  let equivSlice : coordSlice (F := F) I ≃ ((i : I) → {a : F // a ≠ 0}) :=
    { toFun := fun x i ↦ ⟨x.1 i.1, (mem_coordSlice_iff.mp x.2 i.1).mpr i.2⟩
      invFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ I then (f ⟨i, hi⟩).1 else 0, by
        rw [mem_coordSlice_iff]
        intro i
        by_cases hi : i ∈ I
        · simp [hi, (f ⟨i, hi⟩).2]
        · simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ I
        · simp [hi]
        · have hxi : x i = 0 := by
            by_contra hne
            exact hi ((mem_coordSlice_iff.mp hx i).mp hne)
          simp [hi, hxi]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        simp [hi] }
  have hsum_eq :
      (∑ x ∈ coordSlice (F := F) I, e (s * quadNormSq x - m ⬝ᵥ x)) =
        ∑ f : ((i : I) → {a : F // a ≠ 0}),
          ∏ i : I, e (s * (f i).1 ^ 2 - m i.1 * (f i).1) := by
    rw [← Finset.sum_coe_sort (coordSlice (F := F) I)]
    refine Fintype.sum_equiv equivSlice _ _ fun x ↦ ?_
    have hquad : quadNormSq x.1 = ∑ i : I, (equivSlice x i).1 ^ 2 := by
      rw [quadNormSq_def]
      have hite :
          ∑ i : Fin d, x.1 i ^ 2 = ∑ i : Fin d, if i ∈ I then x.1 i ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · simp [hi]
        · have hxi : x.1 i = 0 := by
            by_contra hne
            exact hi ((mem_coordSlice_iff.mp x.2 i).mp hne)
          simp [hi, hxi]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort I]
      rfl
    have hdot : m ⬝ᵥ x.1 = ∑ i : I, m i.1 * (equivSlice x i).1 := by
      rw [dotProduct]
      have hite :
          ∑ i : Fin d, m i * x.1 i = ∑ i : Fin d, if i ∈ I then m i * x.1 i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · simp [hi]
        · have hxi : x.1 i = 0 := by
            by_contra hne
            exact hi ((mem_coordSlice_iff.mp x.2 i).mp hne)
          simp [hi, hxi]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort I]
      rfl
    have harg :
        s * quadNormSq x.1 - m ⬝ᵥ x.1 =
          ∑ i : I, (s * (equivSlice x i).1 ^ 2 - m i.1 * (equivSlice x i).1) := by
      rw [hquad, hdot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hmap : ∀ (S : Finset I) (g : I → F), e (∑ i ∈ S, g i) = ∏ i ∈ S, e (g i) := by
      intro S g
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, e.map_add_eq_mul, ih]
    rw [harg, hmap Finset.univ]
  rw [hsum_eq, ← Fintype.prod_sum (fun i : I ↦ fun a : {a : F // a ≠ 0} ↦
    e (s * a.1 ^ 2 - m i.1 * a.1))]
  have hfactor (i : I) :
      (∑ a : {a : F // a ≠ 0}, e (s * a.1 ^ 2 - m i.1 * a.1)) =
        (∑ u : F, e (s * u ^ 2 - m i.1 * u)) - 1 := by
    have hcompl := (Equiv.sumCompl (fun u : F ↦ u = 0)).sum_comp
      (fun u : F ↦ e (s * u ^ 2 - m i.1 * u))
    rw [Fintype.sum_sum_type] at hcompl
    have hzero : (∑ u : {u : F // u = 0}, e (s * u.1 ^ 2 - m i.1 * u.1)) = 1 := by
      have hsub (u : {u : F // u = 0}) : e (s * u.1 ^ 2 - m i.1 * u.1) = 1 := by
        simp [u.2]
      simp [hsub]
    have hcompl' :
        1 + ∑ a : {a : F // a ≠ 0}, e (s * a.1 ^ 2 - m i.1 * a.1) =
          ∑ u : F, e (s * u ^ 2 - m i.1 * u) := by
      rw [← hzero]
      exact hcompl
    exact eq_sub_of_add_eq' hcompl'
  simp_rw [hfactor]
  exact Finset.prod_coe_sort I (fun i ↦ (∑ u : F, e (s * u ^ 2 - m i * u)) - 1)

end LevelSetSums

/-! ### Preliminary level-set formula (Lemma 3.1) -/

section Lemma31

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- **Preliminary computation for $s \neq 0$**: for any primitive additive
character `e` in odd characteristic, $\alpha \le d$, and $s \ne 0$,
`∑ x ∈ N_α, e (s * ‖x‖ - m ⬝ᵥ x)` equals
`∑_{|I| = d - α} ∏ i ∈ I, (η(s) * G(η, e) * e (-(m i ^ 2 / (4 * s))) - 1)`. -/
theorem sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {α : ℕ} (hα : α ≤ d)
    {s : F} (hs : s ≠ 0) (m : Fin d → F) :
    ∑ x ∈ coordZeroSlice (F := F) d α, e (s * quadNormSq x - m ⬝ᵥ x) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
        ∏ i ∈ I,
          ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) - 1) := by
  rw [← biUnion_coordSlice_card_eq_coordZeroSlice hα,
    Finset.sum_biUnion (fun I _ J _ hIJ ↦ disjoint_coordSlice hIJ)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [sum_coordSlice_addChar_mul_quadNormSq_sub_dotProduct]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hterm :
      (∑ u : F, e (s * u ^ 2 - m i * u)) =
        (quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) := by
    have hrew : (∑ u : F, e (s * u ^ 2 - m i * u)) = ∑ u : F, e (s * u ^ 2 + (-m i) * u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      ring
    rw [hrew, sum_addChar_mul_sq_add_mul hF he hs (-m i), neg_sq]
  rw [hterm]

/-- **Preliminary computation for $s = 0$**: for any primitive additive
character `e` and $\alpha \le d$, `∑ x ∈ N_α, e (-(m ⬝ᵥ x))` equals
`∑_{|I| = d - α} (q - 1) ^ Z(m_I) * (-1) ^ (d - α - Z(m_I))`. -/
theorem sum_coordZeroSlice_addChar_neg_dotProduct {e : AddChar F ℂ} (he : e.IsPrimitive)
    {α : ℕ} (hα : α ≤ d) (m : Fin d → F) :
    ∑ x ∈ coordZeroSlice (F := F) d α, e (-(m ⬝ᵥ x)) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
        ((Fintype.card F : ℂ) - 1) ^ zeroCountOn I m *
          (-1 : ℂ) ^ (d - α - zeroCountOn I m) := by
  rw [← biUnion_coordSlice_card_eq_coordZeroSlice hα,
    Finset.sum_biUnion (fun I _ J _ hIJ ↦ disjoint_coordSlice hIJ)]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hIcard : I.card = d - α := (Finset.mem_filter.mp hI).2
  have h0 :
      (∑ x ∈ coordSlice (F := F) I, e (-(m ⬝ᵥ x))) =
        ∑ x ∈ coordSlice (F := F) I, e (0 * quadNormSq x - m ⬝ᵥ x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  rw [h0, sum_coordSlice_addChar_mul_quadNormSq_sub_dotProduct]
  have hterm (i : Fin d) :
      (∑ u : F, e (0 * u ^ 2 - m i * u)) - 1 =
        if m i = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
    have hrew : (∑ u : F, e (0 * u ^ 2 - m i * u)) = ∑ u : F, e ((-m i) * u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      ring
    rw [hrew, sum_addChar_mul_eq_ite he (-m i)]
    by_cases hmi : m i = 0 <;> simp [hmi]
  simp_rw [hterm, Finset.prod_ite]
  rw [Finset.prod_const, Finset.prod_const, ← zeroCountOn_def]
  have hne : (I.filter fun i ↦ ¬m i = 0).card = d - α - zeroCountOn I m := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := I) (p := fun i ↦ m i = 0)
    rw [← zeroCountOn_def, hIcard] at hsplit
    omega
  rw [hne]

/-- **Combined level-set Fourier sum ( / )**: unified statement over
both $s \ne 0$ and $s = 0$ for any primitive additive character `e` in odd characteristic. -/
theorem sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {α : ℕ} (hα : α ≤ d) (s : F) (m : Fin d → F) :
    ∑ x ∈ coordZeroSlice (F := F) d α, e (s * quadNormSq x - m ⬝ᵥ x) =
      if s ≠ 0 then
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ∏ i ∈ I,
            ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) - 1)
      else
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ((Fintype.card F : ℂ) - 1) ^ zeroCountOn I m *
            (-1 : ℂ) ^ (d - α - zeroCountOn I m) := by
  split_ifs with hs
  · exact sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero hF he hα hs m
  · push Not at hs
    subst hs
    simpa using sum_coordZeroSlice_addChar_neg_dotProduct he hα m

end Lemma31

/-! ### Sphere Fourier terms `A(m, t)` and `B(m)` and Proposition 3.2 -/

section SphereFourierTransform

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Oscillatory term $A(m, t)$ in the Fourier expansion of the $k$-sphere `kSphereIndicator k t`
relative to an additive character `e`. -/
noncomputable def sphereTermA (e : AddChar F ℂ) (d k : ℕ) (m : Fin d → F) (t : F) : ℂ :=
  ∑ α ∈ Finset.range k,
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
      ∑ s ∈ Finset.univ.erase (0 : F),
        e (-(s * t)) *
          ∏ i ∈ I,
            ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) - 1)

/-- Definitional formula for `sphereTermA`. -/
theorem sphereTermA_def (e : AddChar F ℂ) (d k : ℕ) (m : Fin d → F) (t : F) :
    sphereTermA e d k m t =
      ∑ α ∈ Finset.range k,
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ∑ s ∈ Finset.univ.erase (0 : F),
            e (-(s * t)) *
              ∏ i ∈ I,
                ((quadraticChar F s : ℂ) * gaussSumQuad F e * e (-(m i ^ 2 / (4 * s))) - 1) := by
  rfl

/-- Zero-frequency character-orthogonality term $B(m)$ in the Fourier expansion of the $k$-sphere
`kSphereIndicator k t`. -/
noncomputable def sphereTermB (d k : ℕ) (m : Fin d → F) : ℂ :=
  ∑ α ∈ Finset.range k,
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
      ((Fintype.card F : ℂ) - 1) ^ zeroCountOn I m * (-1 : ℂ) ^ (d - α - zeroCountOn I m)

/-- Definitional formula for `sphereTermB`. -/
theorem sphereTermB_def (d k : ℕ) (m : Fin d → F) :
    sphereTermB (F := F) d k m =
      ∑ α ∈ Finset.range k,
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ((Fintype.card F : ℂ) - 1) ^ zeroCountOn I m *
            (-1 : ℂ) ^ (d - α - zeroCountOn I m) := by
  rfl

/-- Character-orthogonality expansion of `kSphereIndicator k t x`:
`kSphereIndicator k t x = |F|⁻¹ * ∑ s : F, e (s * (kNorm k x - t))`. -/
theorem kSphereIndicator_eq_sum_addChar {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    (k : ℕ) (t : F) (x : Fin d → F) :
    kSphereIndicator k t x =
      (Fintype.card F : ℂ)⁻¹ * ∑ s : F, e (s * (kNorm k x - t)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul :
      ∑ s : F, e (s * (kNorm k x - t)) = ∑ s : F, e ((kNorm k x - t) * s) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
  rw [kSphereIndicator_apply, hmul, sum_addChar_mul_eq_ite he (kNorm k x - t)]
  by_cases hx : kNorm k x = t
  · simp [hx, hq]
  · have hne : kNorm k x - t ≠ 0 := sub_ne_zero.mpr hx
    simp [hx, hne]

/-- **Fourier transform of the $k$-sphere**: for `ringChar F ≠ 2`, primitive
additive character `e : AddChar F ℂ`, `k ≤ d`, and nonzero radius `t ≠ 0`,
`vecFourier e (kSphereIndicator k t) m = |F| ^ (-(d + 1)) * (sphereTermA e d k m t +`
`sphereTermB d k m)`. -/
theorem vecFourier_kSphereIndicator (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d k : ℕ} (hk : k ≤ d) {t : F} (ht : t ≠ 0) (m : Fin d → F) :
    vecFourier e (kSphereIndicator k t) m =
      ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
        (sphereTermA e d k m t + sphereTermB (F := F) d k m) := by
  have hswap :
      vecFourier e (kSphereIndicator k t) m =
        ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
          ∑ s : F, e (-(s * t)) *
            ∑ x : Fin d → F, e (s * kNorm k x - m ⬝ᵥ x) := by
    rw [vecFourier_def]
    simp_rw [kSphereIndicator_eq_sum_addChar he k t]
    have hterm (x : Fin d → F) :
        ((Fintype.card F : ℂ)⁻¹ * ∑ s : F, e (s * (kNorm k x - t))) * e (-(x ⬝ᵥ m)) =
          (Fintype.card F : ℂ)⁻¹ *
            ∑ s : F, e (-(s * t)) * e (s * kNorm k x - m ⬝ᵥ x) := by
      calc ((Fintype.card F : ℂ)⁻¹ * ∑ s : F, e (s * (kNorm k x - t))) * e (-(x ⬝ᵥ m))
          = (Fintype.card F : ℂ)⁻¹ *
              ((∑ s : F, e (s * (kNorm k x - t))) * e (-(x ⬝ᵥ m))) := by
            rw [mul_assoc]
        _ = (Fintype.card F : ℂ)⁻¹ *
              ∑ s : F, e (-(s * t)) * e (s * kNorm k x - m ⬝ᵥ x) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← e.map_add_eq_mul, ← e.map_add_eq_mul, dotProduct_comm x m]
            congr 1
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, ← mul_inv, pow_succ]
  have hpart (s : F) :
      (∑ x : Fin d → F, e (s * kNorm k x - m ⬝ᵥ x)) =
        (∑ α ∈ Finset.range k, ∑ x ∈ coordZeroSlice (F := F) d α, e (s * quadNormSq x - m ⬝ᵥ x)) +
          ∑ α ∈ Finset.Ico k (d + 1), ∑ x ∈ coordZeroSlice (F := F) d α, e (-(m ⬝ᵥ x)) := by
    have huniv :
        (∑ x : Fin d → F, e (s * kNorm k x - m ⬝ᵥ x)) =
          ∑ x ∈ (Finset.univ : Finset (Fin d → F)), e (s * kNorm k x - m ⬝ᵥ x) := rfl
    rw [huniv, ← biUnion_coordZeroSlice_eq_univ,
      Finset.sum_biUnion (fun α _ β _ hαβ ↦ disjoint_coordZeroSlice hαβ)]
    have hrange :
        (Finset.range (d + 1)) = Finset.range k ∪ Finset.Ico k (d + 1) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) (Nat.le_succ_of_le hk)).symm
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k (d + 1)) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      rw [Finset.mem_range] at h1
      rw [Finset.mem_Ico] at h2
      omega
    rw [hrange, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hα
      rw [mem_coordZeroSlice_iff] at hx
      rw [kNorm_eq_quadNormSq_of_lt (hx.symm ▸ hα)]
    · refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Ico] at hα
      rw [mem_coordZeroSlice_iff] at hx
      rw [kNorm_eq_zero_of_le (hx.symm ▸ hα.1), mul_zero, zero_sub]
  have htail_vanish :
      ∑ s : F, e (-(s * t)) *
          ∑ α ∈ Finset.Ico k (d + 1), ∑ x ∈ coordZeroSlice (F := F) d α, e (-(m ⬝ᵥ x)) = 0 := by
    rw [← Finset.sum_mul]
    have hsum_s : ∑ s : F, e (-(s * t)) = 0 := by
      have hrew : ∑ s : F, e (-(s * t)) = ∑ s : F, e ((-t) * s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        ring
      rw [hrew, sum_addChar_mul_eq_ite he (-t), ite_eq_right (neg_ne_zero.mpr ht)]
    rw [hsum_s, zero_mul]
  have hmain :
      (∑ s : F, e (-(s * t)) * ∑ x : Fin d → F, e (s * kNorm k x - m ⬝ᵥ x)) =
        sphereTermA e d k m t + sphereTermB (F := F) d k m := by
    simp_rw [hpart, mul_add, Finset.sum_add_distrib, htail_vanish, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), add_comm]
    congr 1
    · rw [sphereTermA_def]
      have hterm_nz :
          ∑ s ∈ Finset.univ.erase (0 : F),
              e (-(s * t)) *
                ∑ α ∈ Finset.range k,
                  ∑ x ∈ coordZeroSlice (F := F) d α, e (s * quadNormSq x - m ⬝ᵥ x) =
            ∑ s ∈ Finset.univ.erase (0 : F),
              ∑ α ∈ Finset.range k,
                e (-(s * t)) *
                  ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                    ∏ i ∈ I,
                      ((quadraticChar F s : ℂ) * gaussSumQuad F e *
                        e (-(m i ^ 2 / (4 * s))) - 1) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hαd : α ≤ d := le_trans (Finset.mem_range.mp hα).le hk
        rw [sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero hF he hαd hs0 m]
      rw [hterm_nz, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    · rw [sphereTermB_def, zero_mul, neg_zero, e.map_zero_eq_one, one_mul]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαd : α ≤ d := le_trans (Finset.mem_range.mp hα).le hk
      have hrew :
          ∑ x ∈ coordZeroSlice (F := F) d α, e (0 * quadNormSq x - m ⬝ᵥ x) =
            ∑ x ∈ coordZeroSlice (F := F) d α, e (-(m ⬝ᵥ x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
      rw [hrew, sum_coordZeroSlice_addChar_neg_dotProduct he hαd m]
  rw [hswap, hmain]

end SphereFourierTransform

/-! ### Compiled-source discrepancy counterexamples for Section 3 -/

section Section3ErrataWitnesses

/-- Disproof of Proposition  at $t = 0$: over $F = \mathrm{ZMod}\,3$, $d = 2$, $k = 1$,
and $m = 0$, $\widehat{S_1^0}(0) = 5/9 \neq 0 = 3^{-3}(A(0, 0) + B(0))$. -/
theorem prop_FSF_false_at_zero :
    let F := ZMod 3
    let e := stdChar F
    vecFourier e (kSphereIndicator (F := F) 1 (0 : F)) (0 : Fin 2 → F) ≠
      ((Fintype.card F : ℂ) ^ (2 + 1))⁻¹ *
        (sphereTermA e 2 1 (0 : Fin 2 → F) 0 + sphereTermB (F := F) 2 1 (0 : Fin 2 → F)) := by
  intro F e
  have hF : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hLHS : vecFourier e (kSphereIndicator (F := F) 1 (0 : F)) (0 : Fin 2 → F) = 5 / 9 := by
    rw [vecFourier_apply_zero]
    have hcard :
        ∑ x : Fin 2 → F, kSphereIndicator 1 (0 : F) x =
          ((kSphere (F := F) 2 1 (0 : F)).card : ℂ) := by
      simp [kSphereIndicator_apply, kSphere_def]
    have hkcard : (kSphere (F := F) 2 1 (0 : F)).card = 5 := by
      simp only [kSphere_def, kNorm_eq_ite_lt (by omega : 1 ≤ 1), zeroCount_def, quadNormSq_def]
      decide
    rw [hcard, hkcard, ZMod.card]
    norm_num
  have hRHS_zero :
      sphereTermA e 2 1 (0 : Fin 2 → F) 0 + sphereTermB (F := F) 2 1 (0 : Fin 2 → F) = 0 := by
    have hLem0 :=
      sum_coordZeroSlice_addChar_neg_dotProduct (F := F) he (d := 2) (by omega : 0 ≤ 2) 0
    have hLemS (s : F) (hs : s ≠ 0) :=
      sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero (F := F) hF he
        (d := 2) (by omega : 0 ≤ 2) hs 0
    have hB :
        sphereTermB (F := F) 2 1 (0 : Fin 2 → F) =
          ∑ x ∈ coordZeroSlice (F := F) 2 0, (1 : ℂ) := by
      rw [sphereTermB_def, Finset.range_one, Finset.sum_singleton]
      simpa using hLem0.symm
    have hA :
        sphereTermA e 2 1 (0 : Fin 2 → F) 0 =
          ∑ s ∈ Finset.univ.erase (0 : F),
            ∑ x ∈ coordZeroSlice (F := F) 2 0, e (s * quadNormSq x) := by
      rw [sphereTermA_def, Finset.range_one, Finset.sum_singleton, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      simpa using (hLemS s hs0).symm
    have hcomb :
        sphereTermA e 2 1 (0 : Fin 2 → F) 0 + sphereTermB (F := F) 2 1 (0 : Fin 2 → F) =
          ∑ x ∈ coordZeroSlice (F := F) 2 0, ∑ s : F, e (s * quadNormSq x) := by
      rw [hA, hB, add_comm]
      have hcomm :
          (∑ s ∈ Finset.univ.erase (0 : F),
              ∑ x ∈ coordZeroSlice (F := F) 2 0, e (s * quadNormSq x)) =
            ∑ x ∈ coordZeroSlice (F := F) 2 0,
              ∑ s ∈ Finset.univ.erase (0 : F), e (s * quadNormSq x) :=
        Finset.sum_comm
      rw [hcomm, ← Finset.sum_add_distrib]
      have hre (x : Fin 2 → F) :
          (1 : ℂ) + ∑ s ∈ Finset.univ.erase (0 : F), e (s * quadNormSq x) =
            ∑ s : F, e (s * quadNormSq x) := by
        rw [← Finset.add_sum_erase Finset.univ (fun s ↦ e (s * quadNormSq x)) (Finset.mem_univ 0),
          zero_mul, e.map_zero_eq_one]
      exact Finset.sum_congr rfl fun x _ ↦ hre x
    rw [hcomb]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hquad_ne : quadNormSq x ≠ 0 := by
      have hall : ∀ y : Fin 2 → ZMod 3,
          (Finset.univ.filter fun i : Fin 2 ↦ y i = 0).card = 0 →
            (∑ i : Fin 2, y i ^ 2) ≠ 0 := by decide
      rw [quadNormSq_def]
      exact hall x (by simpa [mem_coordZeroSlice_iff, zeroCount_def] using hx)
    have hrew : (∑ s : F, e (s * quadNormSq x)) = ∑ s : F, e (quadNormSq x * s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm]
    rw [hrew, sum_addChar_mul_eq_ite he (quadNormSq x), ite_eq_right hquad_ne]
  rw [hLHS, hRHS_zero, mul_zero]
  norm_num

/-- Counterexample showing Lemma  cannot retain the standard Gauss sum
$\mathcal{G}_1$ (`gaussSumQuad F (stdChar F)`) after switching to an arbitrary nontrivial additive
character $\chi$: for $F = \mathrm{ZMod}\,3$, $d = 1$, $\alpha = 0$, $s = 1$, $m = 0$, and
$\chi = \chi_2 = \mathrm{stdCharShift}\,F\,2$, the true RHS uses `gaussSumQuad F χ = -mathcal{G}_1`
rather than $\mathcal{G}_1$. -/
theorem lem3_1_false_arbitrary_char_vs_stdChar :
    let F := ZMod 3
    let e := stdCharShift F 2
    ∑ x ∈ coordZeroSlice (F := F) 1 0,
        e ((1 : F) * quadNormSq x - (0 : Fin 1 → F) ⬝ᵥ x) ≠
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin 1))).filter (fun I ↦ I.card = 1 - 0),
        ∏ i ∈ I,
          ((quadraticChar F 1 : ℂ) * gaussSumQuad F (stdChar F) *
            e (-((0 : Fin 1 → F) i ^ 2 / (4 * 1))) - 1) := by
  intro F e
  have hF : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have h2ne : (2 : F) ≠ 0 := by decide
  have he : e.IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one ((AddChar.FiniteField.isPrimitive_stdAddChar F) h2ne)
  have hLHS := sum_coordZeroSlice_addChar_mul_quadNormSq_sub_dotProduct_ne_zero
    (F := F) hF he (d := 1) (by omega : 0 ≤ 1) (one_ne_zero : (1 : F) ≠ 0) 0
  have hfilt :
      ((Finset.univ : Finset (Finset (Fin 1))).filter (fun I ↦ I.card = 1 - 0)) =
        {Finset.univ} := by
    decide
  rw [hLHS]
  simp_rw [hfilt, Finset.sum_singleton]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, AddChar.map_zero_eq_one, map_one, Int.cast_one, one_mul,
    mul_one]
  have hG2 : gaussSumQuad F e = -gaussSumQuad F (stdChar F) := by
    rw [gaussSumQuad_def, gaussSumQuad_def]
    have hu := gaussSum_mulShift_eq ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (stdChar F) (Units.mk0 (2 : F) h2ne)
    simp only [Units.val_mk0, MulChar.inv_apply', MulChar.ringHomComp_apply] at hu
    have hq2 : (quadraticChar F) (2 : F)⁻¹ = -1 := by
      have hinv2 : (2 : F)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
      rw [hinv2, quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two hF h2ne, ZMod.card]
      decide
    change gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e = _ at hu
    rw [hu, hq2]
    norm_num
  have hG1_ne : gaussSumQuad F (stdChar F) ≠ 0 := by
    intro h0
    have hnorm := norm_gaussSumQuad hF (AddChar.FiniteField.isPrimitive_stdAddChar F)
    rw [h0, norm_zero, ZMod.card] at hnorm
    have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
    norm_num at hnorm
    linarith
  rw [hG2]
  intro heq
  apply hG1_ne
  linear_combination -(heq / 2)

end Section3ErrataWitnesses

end Papers.arxiv_2601_00529

end
