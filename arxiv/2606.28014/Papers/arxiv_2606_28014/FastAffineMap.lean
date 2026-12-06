module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28014.FastHomogeneousMap

/-!
# The Affine Fast Extended Triangle Map and Section 11 Graphs

Formalization of Sections 2.2, 10.1, 11, and the base affine fast map of Section 12 of Joe Fox
and Thomas Garrity, *The Natural Extension for the Triangle Map (a Multi-dimensional Continued
Fraction) with An Internal Symmetry from Young Conjugation* (`arXiv:2606.28014v2`,
`Garrity-Fox_Tree_Structure.tex`, lines 142–189, 1756–1859, 1905–2153, and 2167–2175), proved
under standard Lean axioms.

## Main declarations

- **Base affine fast map**: `affineBaseFastDomain`, `affineBaseFastStep`, `affineBaseFastIndex`,
  `affineBaseFastMap`, `affineBaseFastStep_mem_affineSimplex`,
  `affineBaseFastStep_eq_iterate_affineBaseTriMap`, `affineBaseFastMap_one_apply`.
- **Affine extended fast maps & intertwining**: `affineFastStep`, `affineFastStepInv`,
  `affineFastDualStep`, `affineFastDualStepInv`, `teichFlow_extFastStep`,
  `affineProj_extFastStep`, `affineProj_extFastDualStep`, `affineFastStep_one_apply`,
  `affineFastDualStep_one_apply`, `affineFastStep_eq_comp_iterate`.
- **Domains, bijections, Proposition 11.1 & Section 11 curves**: `affineFastDom`, `affineFastImg`,
  `affineFastDualDom`, `affineFastDualImg`, `bijOn_affineFastStep`, `bijOn_affineFastDualStep`,
  `affineFastDualStep_affineYoungConj_affineFastStep`,
  `bijOn_affineYoungConj_affineFastDom_affineFastDualImg`,
  `bijOn_affineYoungConj_affineFastImg_affineFastDualDom`, `mem_affineFastDom_one_iff`,
  `mem_affineFastImg_one_iff`, `mem_affineFastDualDom_one_iff`, `mem_affineFastDualImg_one_iff`,
  `mem_affineNablaZero_one_eq_arnouxNogueira`.
- **Global map (Definition 10.1), non-vacuity & source-formula notes**: `affineFastIndex`,
  `affineFastMap`, `affineFastInvIndex`, `affineFastMapInv`, `bijOn_affineFastMap`,
  `bijOn_affineFastMapInv`, `fst_affineFastMap`, `affineFastMap_one_N_one_apply`,
  `mem_iUnion_affineFastDom_one_N_one_iff`, `nonempty_affineFastDom`,
  `affineFastDualStep_sourceFormula_counterexample`,
  `affineFastDualStep_one_sourceFormula_counterexample`.

## Source correspondence & formalization notes

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Sections 2.2, 10.1, 11, 12):
- Arnoux–Nogueira $\Sigma$ (line 149) and $\tilde{G}$ (line 188); $\tilde{G}_n^A$,
  $(\tilde{G}_n^*)^A$, Definition 10.1 ($\tilde{G}^A$); Section 11 $m = 1$ boundary curves and
  Proposition 11.1 ($\mathcal{Y}_A$ bijections); Section 12 base map $G$.
- Discrepancies (lines 1795–1797, 1812, 1856, 2174): $(\tilde{G}_n^*)^A$ prints
  $t_1 - n(1 - t_m)$ and $1 - t_m$ instead of $(n + 1)t_1 - n$ and $1 - t_1$; $m = 1$ prints
  an extra factor $(N - tu) + u$ in the second coordinate; Definition 10.1 uses $N$ for the
  branch index $n$; line 2174 writes $1 - t_1 - k t_m \ge 0$ for the branch of $G$, whereas
  `affineBaseFastDomain` uses strict $> 0$ so $G^A$ lands in the open simplex $\triangle_m^A$.
  (In `v2`, lines 1824–1828 already fixed the earlier draft typos in the $m = 1$ domain bounds.)
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators

private lemma floor_eq_of_bounds {x y : ℝ} {n : ℕ} (hy : 0 < y)
    (h1 : (n : ℝ) * y < x) (h2 : x < ((n : ℝ) + 1) * y) : ⌊x / y⌋₊ = n := by
  have hlo : (n : ℝ) < x / y := (lt_div_iff₀ hy).mpr h1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hlo.le)).mpr ⟨hlo.le, (div_lt_iff₀ hy).mpr h2⟩

private lemma disjoint_of_interval_bounds (x : ℝ) {y : ℝ} {n₁ n₂ : ℕ} (hy : 0 < y) (hne : n₁ ≠ n₂)
    (h1l : (n₁ : ℝ) * y < x) (h1u : x < ((n₁ : ℝ) + 1) * y)
    (h2l : (n₂ : ℝ) * y < x) (h2u : x < ((n₂ : ℝ) + 1) * y) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := mul_le_mul_of_nonneg_right (show (n₁ : ℝ) + 1 ≤ n₂ by exact_mod_cast hlt) hy.le
    linarith
  · have := mul_le_mul_of_nonneg_right (show (n₂ : ℝ) + 1 ≤ n₁ by exact_mod_cast hgt) hy.le
    linarith

private lemma iterate_comm {α : Type*} {f g h : α → α} (hc : ∀ x, h (f x) = g (h x)) (n : ℕ)
    (x : α) : h (f^[n] x) = g^[n] (h x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, ih]

private lemma bijOn_of_inv_on {α : Type*} {f g : α → α} {A B : Set α}
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y) : Set.BijOn f A B :=
  ⟨hf, fun x hx y hy h ↦ by rw [← hgf x hx, ← hgf y hy, h],
    fun y hy ↦ ⟨g y, hg y hy, hfg y hy⟩⟩

private lemma sub_sum_mul_affineProj {m : ℕ} {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp0 : p.1 0 ≠ 0)
    (hsum : ∑ i, p.1 i * p.2 i = N) :
    N - ∑ i, (affineProj m p).1 i * (affineProj m p).2 i = p.1 0 * p.2 0 := by
  have hterm : ∑ i : Fin m, (affineProj m p).1 i * (affineProj m p).2 i =
      ∑ i : Fin m, p.1 i.succ * p.2 i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [affineProj_fst, affineProj_snd]; field_simp
  rw [hterm, ← hsum, Fin.sum_univ_succ]; ring

private lemma iterate_sum_mul_extTriStepOne {m : ℕ} [NeZero m] (k : ℕ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ∑ i, ((extTriStepOne m)^[k] p).1 i * ((extTriStepOne m)^[k] p).2 i = ∑ i, p.1 i * p.2 i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', sum_mul_extTriStepOne, ih]

private lemma fst_iterate_affineTriMap {m : ℕ} [NeZero m] (N : ℝ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) (k : ℕ) :
    ((affineTriMap m N)^[k] q).1 = (affineBaseTriMap m)^[k] q.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fst_affineTriMap, ih]

private lemma teichFlow_inv_of_comm {m : ℕ}
    {f g : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hf : ∀ s x, teichFlow m s (f x) = f (teichFlow m s x))
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
    (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (g p) = g (teichFlow m s p) := by
  rw [← hgf (teichFlow m s (g p)), ← hf, hfg]

private lemma affineProj_comm_of_teichFlow {m : ℕ} {N : ℝ}
    {f : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hc : ∀ s x, teichFlow m s (f x) = f (teichFlow m s x))
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m (f p) = affineProj m (f (affineSection m N (affineProj m p))) := by
  rw [affineSection_affineProj hp, teichNorm_eq_teichFlow_neg_log (triCone_pos hp.1 0), ← hc,
    affineProj_teichFlow]

section BaseAffineFastMap
section Explicit
variable (m : ℕ) [NeZero m] (n : ℕ)

/-- The $n$-th base affine fast domain on $\triangle_m^A$. -/
def affineBaseFastDomain : Set (Fin m → ℝ) :=
  {t ∈ affineSimplex m | 0 < 1 - t 0 - (n : ℝ) * t (affineIdxLast m) ∧
    1 - t 0 - ((n : ℝ) + 1) * t (affineIdxLast m) < 0}
lemma affineBaseFastDomain_def :
    affineBaseFastDomain m n = {t ∈ affineSimplex m |
      0 < 1 - t 0 - (n : ℝ) * t (affineIdxLast m) ∧
      1 - t 0 - ((n : ℝ) + 1) * t (affineIdxLast m) < 0} := by rfl

/-- The $n$-th base affine fast branch $G_n^A = T_0^A \circ (T_1^A)^n$ on $\mathbb{R}^m$. -/
noncomputable def affineBaseFastStep (t : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if hi : i.val + 1 < m then t ⟨i.val + 1, hi⟩ / t 0
    else (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0
lemma affineBaseFastStep_def (t : Fin m → ℝ) :
    affineBaseFastStep m n t = fun i ↦ if hi : i.val + 1 < m then t ⟨i.val + 1, hi⟩ / t 0
      else (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0 := by rfl
@[simp, grind =] lemma affineBaseFastStep_apply (t : Fin m → ℝ) (i : Fin m) :
    affineBaseFastStep m n t i = if hi : i.val + 1 < m then t ⟨i.val + 1, hi⟩ / t 0
      else (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0 := by rfl

/-- The affine Gauss acceleration index $\lfloor (1 - t_1) / t_m \rfloor$. -/
noncomputable def affineBaseFastIndex (t : Fin m → ℝ) : ℕ := ⌊(1 - t 0) / t (affineIdxLast m)⌋₊
lemma affineBaseFastIndex_def (t : Fin m → ℝ) :
    affineBaseFastIndex m t = ⌊(1 - t 0) / t (affineIdxLast m)⌋₊ := by rfl

/-- The global base affine fast (Gauss) map $G^A$ on $\mathbb{R}^m$. -/
noncomputable def affineBaseFastMap (t : Fin m → ℝ) : Fin m → ℝ :=
  affineBaseFastStep m (affineBaseFastIndex m t) t
lemma affineBaseFastMap_def (t : Fin m → ℝ) :
    affineBaseFastMap m t = affineBaseFastStep m (affineBaseFastIndex m t) t := by rfl

/-- The domains `affineBaseFastDomain m n` are pairwise disjoint across $n \in \mathbb{N}$. -/
theorem pairwise_disjoint_affineBaseFastDomain :
    Pairwise fun n₁ n₂ ↦ Disjoint (affineBaseFastDomain m n₁) (affineBaseFastDomain m n₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun t h1 h2 ↦
    disjoint_of_interval_bounds (1 - t 0) (affineSimplex_pos h1.1 (affineIdxLast m)) hne
      (by linarith [h1.2.1]) (by linarith [h1.2.2]) (by linarith [h2.2.1]) (by linarith [h2.2.2])
end Explicit

section Implicit
variable {m : ℕ} [NeZero m] {n : ℕ} {t : Fin m → ℝ}

@[simp, grind =] lemma mem_affineBaseFastDomain_iff :
    t ∈ affineBaseFastDomain m n ↔ t ∈ affineSimplex m ∧
      0 < 1 - t 0 - (n : ℝ) * t (affineIdxLast m) ∧
      1 - t 0 - ((n : ℝ) + 1) * t (affineIdxLast m) < 0 := by rfl
lemma affineBaseFastStep_of_lt {i : Fin m} (hi : i.val + 1 < m) :
    affineBaseFastStep m n t i = t ⟨i.val + 1, hi⟩ / t 0 := by simp [affineBaseFastStep_apply, hi]
lemma affineBaseFastStep_last :
    affineBaseFastStep m n t (affineIdxLast m) =
      (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0 := by
  rw [affineBaseFastStep_apply]; split_ifs with h
  · simp only [affineIdxLast_val] at h; have := NeZero.pos m; omega
  · rfl
lemma affineBaseFastStep_one_apply (t : Fin 1 → ℝ) :
    affineBaseFastStep 1 n t = fun _ ↦ (1 - ((n : ℝ) + 1) * t 0) / t 0 := by
  ext i; rw [Subsingleton.elim i (affineIdxLast 1), affineBaseFastStep_last, affineIdxLast_one]
  ring
@[grind =] lemma cons_one_mem_fastTriDomain_iff :
    Fin.cons (1 : ℝ) t ∈ fastTriDomain m n ↔ t ∈ affineBaseFastDomain m n := by
  rw [mem_fastTriDomain_iff, mem_affineBaseFastDomain_iff, cons_one_mem_triCone_iff,
    Fin.cons_zero, idx1_eq_succ_zero, Fin.cons_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ]

/-- `affineBaseFastStep m n` maps `affineBaseFastDomain m n` into `affineSimplex m`. -/
theorem affineBaseFastStep_mem_affineSimplex (ht : t ∈ affineBaseFastDomain m n) :
    affineBaseFastStep m n t ∈ affineSimplex m := by
  have ht0 : 0 < t 0 := affineSimplex_pos ht.1 0
  have hcons : Fin.cons (1 : ℝ) (affineBaseFastStep m n t) =
      (t 0)⁻¹ • fastTriStep m n (Fin.cons (1 : ℝ) t) := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, fastTriStep_zero, idx1_eq_succ_zero,
        Fin.cons_succ, inv_mul_cancel₀ ht0.ne']
    · rw [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, affineBaseFastStep_apply]
      split_ifs with hj
      · exact (fastTriStep_castSucc m n (Fin.cons 1 t) ⟨j.val + 1, hj⟩ ▸ by
          rw [Fin.cons_succ, inv_mul_eq_div])
      · have hl : j = affineIdxLast m := Fin.ext (by simp; have := j.isLt; omega)
        rw [hl, Fin.succ_affineIdxLast, fastTriStep_last, Fin.cons_zero, idx1_eq_succ_zero,
          Fin.cons_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ, inv_mul_eq_div]
  rw [← cons_one_mem_triCone_iff, hcons]
  exact smul_mem_triCone (inv_pos.mpr ht0)
    (fastTriStep_mem_triCone (cons_one_mem_fastTriDomain_iff.mpr ht))

/-- On `affineBaseFastDomain m n`, the affine acceleration index equals $n$. -/
theorem affineBaseFastIndex_eq_of_mem (ht : t ∈ affineBaseFastDomain m n) :
    affineBaseFastIndex m t = n :=
  floor_eq_of_bounds (affineSimplex_pos ht.1 (affineIdxLast m))
    (by linarith [ht.2.1]) (by linarith [ht.2.2])

/-- On `affineBaseFastDomain m n`, `affineBaseFastMap m` agrees with `affineBaseFastStep m n`. -/
theorem affineBaseFastMap_eq_step_of_mem (ht : t ∈ affineBaseFastDomain m n) :
    affineBaseFastMap m t = affineBaseFastStep m n t := by
  rw [affineBaseFastMap_def, affineBaseFastIndex_eq_of_mem ht]

/-- For $m = 1$ and $t \in \mathrm{Domain}(G_n^A)$, $\lfloor 1 / t_0 \rfloor = n + 1$. -/
theorem floor_one_div_eq_of_mem_affineBaseFastDomain_one {t : Fin 1 → ℝ}
    (ht : t ∈ affineBaseFastDomain 1 n) : ⌊1 / t 0⌋₊ = n + 1 := by
  have h1 := ht.2.1; have h2 := ht.2.2; rw [affineIdxLast_one] at h1 h2
  exact floor_eq_of_bounds (affineSimplex_pos ht.1 0)
    (by rw [Nat.cast_add, Nat.cast_one]; linarith) (by rw [Nat.cast_add, Nat.cast_one]; linarith)

/-- Classical Gauss map identity for $m = 1$: $G^A(x) = 1 / x - \lfloor 1 / x \rfloor$. -/
theorem affineBaseFastMap_one_apply {t : Fin 1 → ℝ} (ht : t ∈ affineBaseFastDomain 1 n) :
    affineBaseFastMap 1 t 0 = 1 / t 0 - (⌊1 / t 0⌋₊ : ℝ) := by
  have ht0 : t 0 ≠ 0 := (affineSimplex_pos ht.1 0).ne'
  rw [affineBaseFastMap_eq_step_of_mem ht, affineBaseFastStep_one_apply,
    floor_one_div_eq_of_mem_affineBaseFastDomain_one ht, Nat.cast_add, Nat.cast_one]
  field_simp
end Implicit
end BaseAffineFastMap

section AffineExtendedFastSteps
section Defs
variable (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ) (q : (Fin m → ℝ) × (Fin m → ℝ))

/-- The $n$-th affine extended fast branch $\tilde{G}_n^A = \pi \circ \tilde{G}_n \circ s_N$. -/
noncomputable def affineFastStep : (Fin m → ℝ) × (Fin m → ℝ) :=
  affineProj m (extFastStep m n (affineSection m N q))
lemma affineFastStep_def :
    affineFastStep m N n q = affineProj m (extFastStep m n (affineSection m N q)) := by rfl

/-- The inverse branch $(\tilde{G}_n^A)^{-1} = \pi \circ \tilde{G}_n^{-1} \circ s_N$. -/
noncomputable def affineFastStepInv : (Fin m → ℝ) × (Fin m → ℝ) :=
  affineProj m (extFastStepInv m n (affineSection m N q))
lemma affineFastStepInv_def :
    affineFastStepInv m N n q = affineProj m (extFastStepInv m n (affineSection m N q)) := by rfl

/-- The $n$-th dual affine extended fast branch
$(\tilde{G}_n^*)^A = \pi \circ \tilde{G}_n^* \circ s_N$. -/
noncomputable def affineFastDualStep : (Fin m → ℝ) × (Fin m → ℝ) :=
  affineProj m (extFastDualStep m n (affineSection m N q))
lemma affineFastDualStep_def :
    affineFastDualStep m N n q =
      affineProj m (extFastDualStep m n (affineSection m N q)) := by rfl

/-- The inverse dual branch $((\tilde{G}_n^*)^A)^{-1} =
\pi \circ (\tilde{G}_n^*)^{-1} \circ s_N$. -/
noncomputable def affineFastDualStepInv : (Fin m → ℝ) × (Fin m → ℝ) :=
  affineProj m (extFastDualStepInv m n (affineSection m N q))
lemma affineFastDualStepInv_def :
    affineFastDualStepInv m N n q =
      affineProj m (extFastDualStepInv m n (affineSection m N q)) := by rfl

/-- First coordinate of $\tilde{G}_n^A$ agrees with $G_n^A$. -/
@[simp, grind =] theorem affineFastStep_fst :
    (affineFastStep m N n q).1 = affineBaseFastStep m n q.1 := by
  ext i
  simp only [affineFastStep_def, affineProj_fst, extFastStep_fst, fastTriStep_zero,
    affineSection_fst, idx1_eq_succ_zero, Fin.cons_succ, affineBaseFastStep_apply]
  split_ifs with hi
  · exact congrArg (· / q.1 0) (fastTriStep_castSucc m n (Fin.cons 1 q.1) ⟨i.val + 1, hi⟩)
  · have hl : i = affineIdxLast m := Fin.ext (by simp; have := i.isLt; omega)
    rw [hl, Fin.succ_affineIdxLast, fastTriStep_last, Fin.cons_zero, idx1_eq_succ_zero,
      Fin.cons_succ, ← Fin.succ_affineIdxLast, Fin.cons_succ]

/-- Last multiplicity coordinate of $\tilde{G}_n^A$: $t_1 u_0$. -/
@[simp, grind =] theorem affineFastStep_snd_last :
    (affineFastStep m N n q).2 (affineIdxLast m) = q.1 0 * (N - ∑ i, q.1 i * q.2 i) := by
  rw [affineFastStep_def, affineProj_snd]; dsimp only
  simp only [extFastStep_fst, fastTriStep_zero, Fin.succ_affineIdxLast, extFastStep_snd_last,
    affineSection_fst, affineSection_snd, idx1_eq_succ_zero, Fin.cons_succ, Fin.cons_zero]

/-- Penultimate multiplicity coordinate of $\tilde{G}_n^A$ ($m \ge 2$): $t_1(n u_0 + u_m)$. -/
theorem affineFastStep_snd_prev_of_two_le (hm : 2 ≤ m) :
    (affineFastStep m N n q).2 ⟨m - 2, by omega⟩ =
      q.1 0 * ((n : ℝ) * (N - ∑ i, q.1 i * q.2 i) + q.2 (affineIdxLast m)) := by
  have hs : (⟨m - 2, by omega⟩ : Fin m).succ = (affineIdxLast m).castSucc :=
    Fin.ext (by simp; omega)
  rw [affineFastStep_def, affineProj_snd]; dsimp only
  rw [extFastStep_fst, fastTriStep_zero, hs, extFastStep_snd_prev_of_two_le _ _ hm]
  simp only [affineSection_fst, affineSection_snd, idx1_eq_succ_zero, Fin.cons_succ,
    Fin.cons_zero, ← Fin.succ_affineIdxLast]

/-- Leading multiplicity coordinates of $\tilde{G}_n^A$ ($i + 2 < m$): $t_1 u_{i+1}$. -/
theorem affineFastStep_snd_of_lt_sub_two {i : Fin m} (hi : i.val + 2 < m) :
    (affineFastStep m N n q).2 i = q.1 0 * q.2 ⟨i.val + 1, by omega⟩ := by
  have hj0 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have hjl : (⟨i.val + 1, by omega⟩ : Fin m).succ ≠ Fin.last m := Fin.ne_of_val_ne (by simp; omega)
  rw [affineFastStep_def, affineProj_snd]; dsimp only
  rw [extFastStep_fst, fastTriStep_zero,
    show i.succ = (⟨i.val + 1, by omega⟩ : Fin m).castSucc from rfl, extFastStep_snd_castSucc,
    ite_eq_right hj0, ite_eq_right hjl]
  simp only [affineSection_fst, affineSection_snd, idx1_eq_succ_zero, Fin.cons_succ]

/-- Explicit $m = 1$ formula for `affineFastStep 1 N n`. -/
theorem affineFastStep_one_apply (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    affineFastStep 1 N n q =
      (fun _ ↦ (1 - ((n : ℝ) + 1) * q.1 0) / q.1 0, fun _ ↦ q.1 0 * (N - q.1 0 * q.2 0)) := by
  refine Prod.ext ?_ ?_ <;> ext i
  · rw [Subsingleton.elim i 0, affineFastStep_fst, affineBaseFastStep_one_apply]
  · rw [Subsingleton.elim i (affineIdxLast 1), affineFastStep_snd_last, Fin.sum_univ_one]

/-- Arnoux–Nogueira $N = 1$, $m = 1$ second-coordinate formula $x - x^2 t$. -/
theorem affineFastStep_one_N_one_snd (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (affineFastStep 1 1 n q).2 0 = q.1 0 - (q.1 0) ^ 2 * q.2 0 := by
  rw [affineFastStep_one_apply]; ring

/-- Coordinate formula for the first component of $(\tilde{G}_n^*)^A$. -/
@[simp, grind =] theorem affineFastDualStep_fst_apply (i : Fin m) :
    (affineFastDualStep m N n q).1 i =
      if hi : i.val + 1 < m then q.1 ⟨i.val + 1, hi⟩ / (((n : ℝ) + 1) * q.1 0 - (n : ℝ))
      else (1 - q.1 0) / (((n : ℝ) + 1) * q.1 0 - (n : ℝ)) := by
  rw [affineFastDualStep_def, affineProj_fst]; dsimp only
  rw [extFastDualStep_fst_zero, affineSection_fst, idx1_eq_succ_zero, Fin.cons_succ,
    Fin.cons_zero, mul_one]
  split_ifs with hi
  · have hj0 : (⟨i.val + 1, hi⟩ : Fin m) ≠ 0 := Fin.ne_of_val_ne (by simp)
    rw [show i.succ = (⟨i.val + 1, hi⟩ : Fin m).castSucc from rfl,
      extFastDualStep_fst_castSucc_of_ne m n (affineSection m N q) hj0, affineSection_fst,
      Fin.cons_succ]
  · have hl : i = affineIdxLast m := Fin.ext (by simp; have := i.isLt; omega)
    rw [hl, Fin.succ_affineIdxLast, extFastDualStep_fst_last, affineSection_fst,
      Fin.cons_zero, idx1_eq_succ_zero, Fin.cons_succ]

/-- Function-level first component of $(\tilde{G}_n^*)^A$. -/
theorem affineFastDualStep_fst :
    (affineFastDualStep m N n q).1 =
      fun i ↦ if hi : i.val + 1 < m
        then q.1 ⟨i.val + 1, hi⟩ / (((n : ℝ) + 1) * q.1 0 - (n : ℝ))
        else (1 - q.1 0) / (((n : ℝ) + 1) * q.1 0 - (n : ℝ)) :=
  funext (affineFastDualStep_fst_apply m N n q)

/-- Last multiplicity coordinate of $(\tilde{G}_n^*)^A$. -/
@[simp, grind =] theorem affineFastDualStep_snd_last :
    (affineFastDualStep m N n q).2 (affineIdxLast m) =
      (((n : ℝ) + 1) * q.1 0 - (n : ℝ)) *
        (((n : ℝ) + 1) * (N - ∑ i, q.1 i * q.2 i) + (n : ℝ) * q.2 0) := by
  rw [affineFastDualStep_def, affineProj_snd]; dsimp only
  simp only [extFastDualStep_fst_zero, Fin.succ_affineIdxLast, extFastDualStep_snd_last,
    affineSection_fst, affineSection_snd, idx1_eq_succ_zero, Fin.cons_succ, Fin.cons_zero, mul_one]

/-- Leading multiplicity coordinates of $(\tilde{G}_n^*)^A$ ($i + 1 < m$). -/
theorem affineFastDualStep_snd_of_lt_sub_one {i : Fin m} (hi : i.val + 1 < m) :
    (affineFastDualStep m N n q).2 i =
      (((n : ℝ) + 1) * q.1 0 - (n : ℝ)) * q.2 ⟨i.val + 1, hi⟩ := by
  have hj0 : (⟨i.val + 1, hi⟩ : Fin m) ≠ 0 := Fin.ne_of_val_ne (by simp)
  rw [affineFastDualStep_def, affineProj_snd]; dsimp only
  rw [extFastDualStep_fst_zero, show i.succ = (⟨i.val + 1, hi⟩ : Fin m).castSucc from rfl,
    extFastDualStep_snd_castSucc, ite_eq_right hj0]
  simp only [affineSection_fst, affineSection_snd, idx1_eq_succ_zero, Fin.cons_succ,
    Fin.cons_zero, mul_one]

/-- Explicit $m = 1$ formula for `affineFastDualStep 1 N n`. -/
theorem affineFastDualStep_one_apply (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    affineFastDualStep 1 N n q =
      (fun _ ↦ (1 - q.1 0) / (((n : ℝ) + 1) * q.1 0 - (n : ℝ)),
       fun _ ↦ (((n : ℝ) + 1) * q.1 0 - (n : ℝ)) *
         (((n : ℝ) + 1) * (N - q.1 0 * q.2 0) + (n : ℝ) * q.2 0)) := by
  refine Prod.ext ?_ ?_ <;> ext i
  · rw [Subsingleton.elim i 0]; simp
  · rw [Subsingleton.elim i (affineIdxLast 1), affineFastDualStep_snd_last, Fin.sum_univ_one]
end Defs

section TeichAndProj
variable {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}

/-- The Teichmüller flow commutes with `extFastStep m n`. -/
theorem teichFlow_extFastStep (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extFastStep m n p) = extFastStep m n (teichFlow m s p) := by
  rw [extFastStep_def, extFastStep_def, teichFlow_extTriStepZero,
    iterate_comm (fun x ↦ teichFlow_extTriStepOne s x)]

/-- The Teichmüller flow commutes with `extFastStepInv m n`. -/
theorem teichFlow_extFastStepInv (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extFastStepInv m n p) = extFastStepInv m n (teichFlow m s p) :=
  teichFlow_inv_of_comm (fun t x ↦ teichFlow_extFastStep t x)
    (extFastStepInv_extFastStep m n) (extFastStep_extFastStepInv m n) s p

/-- The Teichmüller flow commutes with `extFastDualStep m n`. -/
theorem teichFlow_extFastDualStep (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extFastDualStep m n p) = extFastDualStep m n (teichFlow m s p) := by
  rw [extFastDualStep_def, extFastDualStep_def,
    iterate_comm (fun x ↦ teichFlow_extTriStepOne s x), teichFlow_extTriStepZero]

/-- The Teichmüller flow commutes with `extFastDualStepInv m n`. -/
theorem teichFlow_extFastDualStepInv (s : ℝ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extFastDualStepInv m n p) = extFastDualStepInv m n (teichFlow m s p) :=
  teichFlow_inv_of_comm (fun t x ↦ teichFlow_extFastDualStep t x)
    (extFastDualStepInv_extFastDualStep m n) (extFastDualStep_extFastDualStepInv m n) s p

/-- Intertwining $\pi \circ \tilde{G}_n = \tilde{G}_n^A \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extFastStep (hp : p ∈ partSpace m N) :
    affineProj m (extFastStep m n p) = affineFastStep m N n (affineProj m p) :=
  affineProj_comm_of_teichFlow (fun s x ↦ teichFlow_extFastStep s x) hp

/-- Intertwining $\pi \circ \tilde{G}_n^{-1} = (\tilde{G}_n^A)^{-1} \circ \pi$ on
$\mathcal{P}_m(N)$. -/
theorem affineProj_extFastStepInv (hp : p ∈ partSpace m N) :
    affineProj m (extFastStepInv m n p) = affineFastStepInv m N n (affineProj m p) :=
  affineProj_comm_of_teichFlow (fun s x ↦ teichFlow_extFastStepInv s x) hp

/-- Intertwining $\pi \circ \tilde{G}_n^* = (\tilde{G}_n^*)^A \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extFastDualStep (hp : p ∈ partSpace m N) :
    affineProj m (extFastDualStep m n p) = affineFastDualStep m N n (affineProj m p) :=
  affineProj_comm_of_teichFlow (fun s x ↦ teichFlow_extFastDualStep s x) hp

/-- Intertwining $\pi \circ (\tilde{G}_n^*)^{-1} = ((\tilde{G}_n^*)^A)^{-1} \circ \pi$ on
$\mathcal{P}_m(N)$. -/
theorem affineProj_extFastDualStepInv (hp : p ∈ partSpace m N) :
    affineProj m (extFastDualStepInv m n p) = affineFastDualStepInv m N n (affineProj m p) :=
  affineProj_comm_of_teichFlow (fun s x ↦ teichFlow_extFastDualStepInv s x) hp
end TeichAndProj
end AffineExtendedFastSteps

section AffineFastDomainsAndDuality
section Defs
variable (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ)

/-- The affine fast domain $\mathrm{Domain}(\tilde{G}_n^A)$. -/
def affineFastDom : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affineNablaZero m N | q.1 ∈ affineBaseFastDomain m n}
lemma affineFastDom_def :
    affineFastDom m N n = {q ∈ affineNablaZero m N | q.1 ∈ affineBaseFastDomain m n} := by rfl

/-- The affine fast image $\mathrm{Image}(\tilde{G}_n^A) \subset \tilde{\triangle}_m^A(N)$. -/
def affineFastImg : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  if h : 2 ≤ m then {q ∈ affineNablaZero m N |
    0 < q.2 ⟨m - 2, by omega⟩ - (n : ℝ) * q.2 (affineIdxLast m) ∧
    q.2 ⟨m - 2, by omega⟩ - ((n : ℝ) + 1) * q.2 (affineIdxLast m) < 0}
  else {q ∈ affinePartSpace m N |
    0 < (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 1) * q.2 (affineIdxLast m) ∧
    (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 2) * q.2 (affineIdxLast m) < 0}
lemma affineFastImg_def :
    affineFastImg m N n = if h : 2 ≤ m then {q ∈ affineNablaZero m N |
      0 < q.2 ⟨m - 2, by omega⟩ - (n : ℝ) * q.2 (affineIdxLast m) ∧
      q.2 ⟨m - 2, by omega⟩ - ((n : ℝ) + 1) * q.2 (affineIdxLast m) < 0}
    else {q ∈ affinePartSpace m N |
      0 < (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 1) * q.2 (affineIdxLast m) ∧
      (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 2) * q.2 (affineIdxLast m) < 0} := by rfl

/-- The dual affine fast domain $\mathrm{Domain}((\tilde{G}_n^*)^A)$. -/
def affineFastDualDom : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  if h : 2 ≤ m then {q ∈ affineTriZero m N |
    q.1 ⟨1, h⟩ < ((n : ℝ) + 1) * q.1 0 - (n : ℝ) ∧
    ((n : ℝ) + 2) * q.1 0 - ((n : ℝ) + 1) < q.1 ⟨1, h⟩}
  else {q ∈ affineTriZero m N |
    ((n : ℝ) + 1 : ℝ) < ((n : ℝ) + 2) * q.1 (affineIdxLast m) ∧
    ((n : ℝ) + 3) * q.1 (affineIdxLast m) < ((n : ℝ) + 2)}
lemma affineFastDualDom_def :
    affineFastDualDom m N n = if h : 2 ≤ m then {q ∈ affineTriZero m N |
      q.1 ⟨1, h⟩ < ((n : ℝ) + 1) * q.1 0 - (n : ℝ) ∧
      ((n : ℝ) + 2) * q.1 0 - ((n : ℝ) + 1) < q.1 ⟨1, h⟩}
    else {q ∈ affineTriZero m N |
      ((n : ℝ) + 1 : ℝ) < ((n : ℝ) + 2) * q.1 (affineIdxLast m) ∧
      ((n : ℝ) + 3) * q.1 (affineIdxLast m) < ((n : ℝ) + 2)} := by rfl

/-- The dual affine fast image $\mathrm{Image}((\tilde{G}_n^*)^A)$. -/
def affineFastDualImg : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affineTriZero m N |
    (n : ℝ) * (N - ∑ i, q.1 i * q.2 i) < q.2 (affineIdxLast m) ∧
    q.2 (affineIdxLast m) < ((n : ℝ) + 1) * (N - ∑ i, q.1 i * q.2 i)}
lemma affineFastDualImg_def :
    affineFastDualImg m N n = {q ∈ affineTriZero m N |
      (n : ℝ) * (N - ∑ i, q.1 i * q.2 i) < q.2 (affineIdxLast m) ∧
      q.2 (affineIdxLast m) < ((n : ℝ) + 1) * (N - ∑ i, q.1 i * q.2 i)} := by rfl

/-- Every image $\mathrm{Image}(\tilde{G}_n^A)$ lies inside $\tilde{\nabla}_0^A(N)$. -/
theorem affineFastImg_subset_affineNablaZero :
    affineFastImg m N n ⊆ affineNablaZero m N := fun q hq ↦ by
  by_cases hm : 2 ≤ m
  · simp only [affineFastImg_def, hm, dite_true, Set.mem_ofPred_eq] at hq; exact hq.1
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; simp only [affineFastImg_def, hm, dite_false, Set.mem_ofPred_eq] at hq
    have := mul_nonneg (Nat.cast_nonneg n) (hq.1.2.1 0).le
    exact ⟨hq.1, by rw [affineIdxLast_one, Fin.sum_univ_one] at hq ⊢; linarith [hq.1.2.1 0]⟩
end Defs

section Membership
variable {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
variable {q : (Fin m → ℝ) × (Fin m → ℝ)}

@[simp, grind =] lemma mem_affineFastDom_iff :
    q ∈ affineFastDom m N n ↔ q ∈ affineNablaZero m N ∧ q.1 ∈ affineBaseFastDomain m n := by rfl
lemma mem_affineFastImg_of_two_le (hm : 2 ≤ m) :
    q ∈ affineFastImg m N n ↔ q ∈ affineNablaZero m N ∧
      0 < q.2 ⟨m - 2, by omega⟩ - (n : ℝ) * q.2 (affineIdxLast m) ∧
      q.2 ⟨m - 2, by omega⟩ - ((n : ℝ) + 1) * q.2 (affineIdxLast m) < 0 := by
  simp [affineFastImg_def, hm]
private lemma mem_affineFastImg_one_raw_iff {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affineFastImg 1 N n ↔ q ∈ affinePartSpace 1 N ∧
      0 < (N - q.1 0 * q.2 0) - ((n : ℝ) + 1) * q.2 0 ∧
      (N - q.1 0 * q.2 0) - ((n : ℝ) + 2) * q.2 0 < 0 := by simp [affineFastImg_def]
lemma mem_affineFastDualDom_of_two_le (hm : 2 ≤ m) :
    q ∈ affineFastDualDom m N n ↔ q ∈ affineTriZero m N ∧
      q.1 ⟨1, hm⟩ < ((n : ℝ) + 1) * q.1 0 - (n : ℝ) ∧
      ((n : ℝ) + 2) * q.1 0 - ((n : ℝ) + 1) < q.1 ⟨1, hm⟩ := by
  simp [affineFastDualDom_def, hm]
private lemma mem_affineFastDualDom_one_raw_iff {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ affineFastDualDom 1 N n ↔ q ∈ affineTriZero 1 N ∧
      ((n : ℝ) + 1 : ℝ) < ((n : ℝ) + 2) * q.1 0 ∧
      ((n : ℝ) + 3) * q.1 0 < ((n : ℝ) + 2) := by simp [affineFastDualDom_def]
@[simp, grind =] lemma mem_affineFastDualImg_iff :
    q ∈ affineFastDualImg m N n ↔ q ∈ affineTriZero m N ∧
      (n : ℝ) * (N - ∑ i, q.1 i * q.2 i) < q.2 (affineIdxLast m) ∧
      q.2 (affineIdxLast m) < ((n : ℝ) + 1) * (N - ∑ i, q.1 i * q.2 i) := by rfl

private lemma mem_partSpace_of_mem_extFastDualDom (hp : p ∈ extFastDualDom m N n) :
    p ∈ partSpace m N := by
  by_cases hm : 2 ≤ m
  · exact ((mem_extFastDualDom_of_two_le hm).mp hp).1.1
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; exact (mem_extFastDualDom_one_iff.mp hp).1
private lemma mem_affinePartSpace_of_mem_affineFastDualDom (hq : q ∈ affineFastDualDom m N n) :
    q ∈ affinePartSpace m N := by
  by_cases hm : 2 ≤ m
  · exact ((mem_affineFastDualDom_of_two_le hm).mp hq).1.1
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; exact (mem_affineFastDualDom_one_raw_iff.mp hq).1.1
private lemma section_mem_iff_of_proj
    {A : Set ((Fin m → ℝ) × (Fin m → ℝ))} {B : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))}
    (hA : A ⊆ affinePartSpace m N) (hB : B ⊆ partSpace m N)
    (h : ∀ p ∈ partSpace m N, affineProj m p ∈ A ↔ p ∈ B) :
    affineSection m N q ∈ B ↔ q ∈ A :=
  ⟨fun hb ↦ by rw [← affineProj_affineSection N q, h _ (hB hb)]; exact hb,
   fun ha ↦ by rwa [← h _ (affineSection_mem_partSpace (hA ha)), affineProj_affineSection]⟩

/-- On `partSpace m N`, $\pi(p) \in \mathrm{Domain}(\tilde{G}_n^A) \iff
p \in \mathrm{Domain}(\tilde{G}_n)$. -/
theorem affineProj_mem_affineFastDom_iff (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineFastDom m N n ↔ p ∈ extFastDom m N n := by
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  rw [mem_affineFastDom_iff, mem_extFastDom_iff, affineProj_mem_affineNablaZero_iff hp,
    mem_affineBaseFastDomain_iff, mem_fastTriDomain_iff]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun _ ↦ hp.1, fun _ ↦ (affineProj_mem_affinePartSpace hp).1⟩ ?_
  simp only [affineProj_fst, ← idx1_eq_succ_zero, Fin.succ_affineIdxLast]
  have h1 : (1 : ℝ) - p.1 (idx1 m) / p.1 0 - (n : ℝ) * (p.1 (Fin.last m) / p.1 0) =
      (p.1 0 - p.1 (idx1 m) - (n : ℝ) * p.1 (Fin.last m)) / p.1 0 := by field_simp
  have h2 : (1 : ℝ) - p.1 (idx1 m) / p.1 0 - ((n : ℝ) + 1) * (p.1 (Fin.last m) / p.1 0) =
      (p.1 0 - p.1 (idx1 m) - ((n : ℝ) + 1) * p.1 (Fin.last m)) / p.1 0 := by field_simp
  rw [h1, h2, lt_div_iff₀ hp0, div_lt_iff₀ hp0, zero_mul]

/-- Section lift equivalence for `extFastDom`. -/
@[grind =] theorem affineSection_mem_extFastDom_iff :
    affineSection m N q ∈ extFastDom m N n ↔ q ∈ affineFastDom m N n :=
  section_mem_iff_of_proj (fun _ h ↦ (mem_affineFastDom_iff.mp h).1.1)
    (fun _ h ↦ (mem_extFastDom_iff.mp h).1.1) (fun _ hp ↦ affineProj_mem_affineFastDom_iff hp)

/-- On `partSpace m N`, $\pi(p) \in \mathrm{Image}(\tilde{G}_n^A) \iff
p \in \mathrm{Image}(\tilde{G}_n)$. -/
theorem affineProj_mem_affineFastImg_iff (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineFastImg m N n ↔ p ∈ extFastImg m N n := by
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  have hsc : ∀ a b c : ℝ,
      (0 < p.1 0 * a - c * (p.1 0 * b) ↔ 0 < a - c * b) ∧
      (p.1 0 * a - c * (p.1 0 * b) < 0 ↔ a - c * b < 0) := fun a b c ↦ by
    rw [show p.1 0 * a - c * (p.1 0 * b) = p.1 0 * (a - c * b) by ring]
    exact ⟨mul_pos_iff_of_pos_left hp0,
      ⟨fun h ↦ by by_contra hle; push Not at hle; have := mul_nonneg hp0.le hle; linarith,
       mul_neg_of_pos_of_neg hp0⟩⟩
  by_cases hm : 2 ≤ m
  · rw [mem_affineFastImg_of_two_le hm, mem_extFastImg_of_two_le hm,
      affineProj_mem_affineNablaZero_iff hp]
    refine and_congr_right fun _ ↦ ?_
    have hs : (⟨m - 2, by omega⟩ : Fin m).succ = (affineIdxLast m).castSucc :=
      Fin.ext (by simp; omega)
    simp only [affineProj_snd, hs, Fin.succ_affineIdxLast, (hsc _ _ _).1, (hsc _ _ _).2]
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; rw [mem_affineFastImg_one_raw_iff, mem_extFastImg_one_iff]
    rw [show N - (affineProj 1 p).1 0 * (affineProj 1 p).2 0 = p.1 0 * p.2 0 by
      simpa [Fin.sum_univ_one] using sub_sum_mul_affineProj hp0.ne' hp.2.2]
    simp only [affineProj_mem_affinePartSpace hp, hp, true_and, affineProj_snd,
      Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl, (hsc _ _ _).1, (hsc _ _ _).2]

/-- Section lift equivalence for `extFastImg`. -/
@[grind =] theorem affineSection_mem_extFastImg_iff :
    affineSection m N q ∈ extFastImg m N n ↔ q ∈ affineFastImg m N n :=
  section_mem_iff_of_proj (fun _ h ↦ (affineFastImg_subset_affineNablaZero m N n h).1)
    (fun _ h ↦ (extFastImg_subset_extNablaZero m N n h).1)
    (fun _ hp ↦ affineProj_mem_affineFastImg_iff hp)

/-- On `partSpace m N`, $\pi(p) \in \mathrm{Domain}((\tilde{G}_n^*)^A) \iff
p \in \mathrm{Domain}(\tilde{G}_n^*)$. -/
theorem affineProj_mem_affineFastDualDom_iff (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineFastDualDom m N n ↔ p ∈ extFastDualDom m N n := by
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  by_cases hm : 2 ≤ m
  · rw [mem_affineFastDualDom_of_two_le hm, mem_extFastDualDom_of_two_le hm,
      affineProj_mem_affineTriZero_iff hp]
    refine and_congr_right fun _ ↦ ?_
    have h1 : ((n : ℝ) + 1) * (p.1 (idx1 m) / p.1 0) - (n : ℝ) =
        (((n : ℝ) + 1) * p.1 (idx1 m) - (n : ℝ) * p.1 0) / p.1 0 := by field_simp
    have h3 : ((n : ℝ) + 2) * (p.1 (idx1 m) / p.1 0) - ((n : ℝ) + 1) =
        (((n : ℝ) + 2) * p.1 (idx1 m) - ((n : ℝ) + 1) * p.1 0) / p.1 0 := by field_simp
    simp only [affineProj_fst, show (⟨1, hm⟩ : Fin m).succ = ⟨2, Nat.lt_succ_of_le hm⟩ from rfl,
      ← idx1_eq_succ_zero, h1, h3, div_lt_div_iff_of_pos_right hp0]
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; rw [mem_affineFastDualDom_one_raw_iff, mem_extFastDualDom_one_iff]
    simp only [affineProj_mem_affineTriZero_iff hp, mem_extTriZero_iff, mem_triConeZero_iff, hp,
      true_and, affineProj_fst, Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl,
      mul_div_assoc']
    rw [lt_div_iff₀ hp0, div_lt_iff₀ hp0]
    exact ⟨fun ⟨⟨_, htri⟩, h1, h2⟩ ↦ ⟨by rw [idx1_one] at htri; linarith, h1, h2⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨⟨hp.1, by rw [idx1_one]; linarith⟩, h1, h2⟩⟩

/-- Section lift equivalence for `extFastDualDom`. -/
@[grind =] theorem affineSection_mem_extFastDualDom_iff :
    affineSection m N q ∈ extFastDualDom m N n ↔ q ∈ affineFastDualDom m N n :=
  section_mem_iff_of_proj (fun _ ↦ mem_affinePartSpace_of_mem_affineFastDualDom)
    (fun _ ↦ mem_partSpace_of_mem_extFastDualDom)
    (fun _ hp ↦ affineProj_mem_affineFastDualDom_iff hp)

/-- On `partSpace m N`, $\pi(p) \in \mathrm{Image}((\tilde{G}_n^*)^A) \iff
p \in \mathrm{Image}(\tilde{G}_n^*)$. -/
theorem affineProj_mem_affineFastDualImg_iff (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineFastDualImg m N n ↔ p ∈ extFastDualImg m N n := by
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  rw [mem_affineFastDualImg_iff, mem_extFastDualImg_iff, affineProj_mem_affineTriZero_iff hp,
    sub_sum_mul_affineProj hp0.ne' hp.2.2]
  simp only [affineProj_snd, Fin.succ_affineIdxLast,
    show (n : ℝ) * (p.1 0 * p.2 0) = p.1 0 * ((n : ℝ) * p.2 0) by ring,
    show ((n : ℝ) + 1) * (p.1 0 * p.2 0) = p.1 0 * (((n : ℝ) + 1) * p.2 0) by ring,
    mul_lt_mul_iff_right₀ hp0]

/-- Section lift equivalence for `extFastDualImg`. -/
@[grind =] theorem affineSection_mem_extFastDualImg_iff :
    affineSection m N q ∈ extFastDualImg m N n ↔ q ∈ affineFastDualImg m N n :=
  section_mem_iff_of_proj (fun _ h ↦ (mem_affineFastDualImg_iff.mp h).1.1)
    (fun _ h ↦ (mem_extFastDualImg_iff.mp h).1.1)
    (fun _ hp ↦ affineProj_mem_affineFastDualImg_iff hp)

private lemma extFastDualStepInv_mem_extFastDualDom (hp : p ∈ extFastDualImg m N n) :
    extFastDualStepInv m n p ∈ extFastDualDom m N n := by
  obtain ⟨r, hr, rfl⟩ := (bijOn_extFastDualStep m N n).surjOn hp
  rwa [extFastDualStepInv_extFastDualStep]

/-- `affineFastStep m N n` maps `affineFastDom m N n` into `affineFastImg m N n`. -/
theorem affineFastStep_mem_affineFastImg (hq : q ∈ affineFastDom m N n) :
    affineFastStep m N n q ∈ affineFastImg m N n := by
  have h := extFastStep_mem_extFastImg (affineSection_mem_extFastDom_iff.mpr hq)
  exact (affineProj_mem_affineFastImg_iff (extFastImg_subset_extNablaZero m N n h).1).mpr h

/-- `affineFastStepInv m N n` maps `affineFastImg m N n` into `affineFastDom m N n`. -/
theorem affineFastStepInv_mem_affineFastDom (hq : q ∈ affineFastImg m N n) :
    affineFastStepInv m N n q ∈ affineFastDom m N n := by
  have h := extFastStepInv_mem_extFastDom (affineSection_mem_extFastImg_iff.mpr hq)
  exact (affineProj_mem_affineFastDom_iff (mem_extFastDom_iff.mp h).1.1).mpr h

/-- Left-inverse identity on `affineFastDom m N n`. -/
theorem affineFastStepInv_affineFastStep (hq : q ∈ affineFastDom m N n) :
    affineFastStepInv m N n (affineFastStep m N n q) = q := by
  have hp := (extFastImg_subset_extNablaZero m N n
    (extFastStep_mem_extFastImg (affineSection_mem_extFastDom_iff.mpr hq))).1
  rw [affineFastStep_def, ← affineProj_extFastStepInv hp, extFastStepInv_extFastStep,
    affineProj_affineSection]

/-- Right-inverse identity on `affineFastImg m N n`. -/
theorem affineFastStep_affineFastStepInv (hq : q ∈ affineFastImg m N n) :
    affineFastStep m N n (affineFastStepInv m N n q) = q := by
  have h := extFastStepInv_mem_extFastDom (affineSection_mem_extFastImg_iff.mpr hq)
  rw [affineFastStepInv_def, ← affineProj_extFastStep (mem_extFastDom_iff.mp h).1.1,
    extFastStep_extFastStepInv, affineProj_affineSection]

/-- `affineFastDualStep m N n` maps `affineFastDualDom m N n` into `affineFastDualImg m N n`. -/
theorem affineFastDualStep_mem_affineFastDualImg (hq : q ∈ affineFastDualDom m N n) :
    affineFastDualStep m N n q ∈ affineFastDualImg m N n := by
  have h := (bijOn_extFastDualStep m N n).mapsTo (affineSection_mem_extFastDualDom_iff.mpr hq)
  exact (affineProj_mem_affineFastDualImg_iff (mem_extFastDualImg_iff.mp h).1.1).mpr h

/-- `affineFastDualStepInv m N n` maps `affineFastDualImg m N n` into
`affineFastDualDom m N n`. -/
theorem affineFastDualStepInv_mem_affineFastDualDom (hq : q ∈ affineFastDualImg m N n) :
    affineFastDualStepInv m N n q ∈ affineFastDualDom m N n := by
  have h := extFastDualStepInv_mem_extFastDualDom (affineSection_mem_extFastDualImg_iff.mpr hq)
  exact (affineProj_mem_affineFastDualDom_iff (mem_partSpace_of_mem_extFastDualDom h)).mpr h

/-- Left-inverse identity for the dual branch on `affineFastDualDom m N n`. -/
theorem affineFastDualStepInv_affineFastDualStep (hq : q ∈ affineFastDualDom m N n) :
    affineFastDualStepInv m N n (affineFastDualStep m N n q) = q := by
  have h := (bijOn_extFastDualStep m N n).mapsTo (affineSection_mem_extFastDualDom_iff.mpr hq)
  rw [affineFastDualStep_def, ← affineProj_extFastDualStepInv (mem_extFastDualImg_iff.mp h).1.1,
    extFastDualStepInv_extFastDualStep, affineProj_affineSection]

/-- Right-inverse identity for the dual branch on `affineFastDualImg m N n`. -/
theorem affineFastDualStep_affineFastDualStepInv (hq : q ∈ affineFastDualImg m N n) :
    affineFastDualStep m N n (affineFastDualStepInv m N n q) = q := by
  have h := extFastDualStepInv_mem_extFastDualDom (affineSection_mem_extFastDualImg_iff.mpr hq)
  rw [affineFastDualStepInv_def,
    ← affineProj_extFastDualStep (mem_partSpace_of_mem_extFastDualDom h),
    extFastDualStep_extFastDualStepInv, affineProj_affineSection]

/-- Affine Young conjugacy: $(\tilde{G}_n^*)^A(\mathcal{Y}_A(\tilde{G}_n^A(q))) =
\mathcal{Y}_A(q)$ on $\mathrm{Domain}(\tilde{G}_n^A)$. -/
theorem affineFastDualStep_affineYoungConj_affineFastStep (hq : q ∈ affineFastDom m N n) :
    affineFastDualStep m N n (affineYoungConj m N (affineFastStep m N n q)) =
      affineYoungConj m N q := by
  have hp1 := (extFastImg_subset_extNablaZero m N n
    (extFastStep_mem_extFastImg (affineSection_mem_extFastDom_iff.mpr hq))).1
  rw [affineFastStep_def, ← affineProj_youngConj hp1,
    ← affineProj_extFastDualStep (youngConj_mem_partSpace hp1),
    extFastDualStep_youngConj_extFastStep, affineYoungConj_eq_affineProj_youngConj]

/-- Dual affine Young conjugacy on $\mathrm{Domain}((\tilde{G}_n^*)^A)$. -/
theorem affineFastStep_affineYoungConj_affineFastDualStep (hq : q ∈ affineFastDualDom m N n) :
    affineFastStep m N n (affineYoungConj m N (affineFastDualStep m N n q)) =
      affineYoungConj m N q := by
  have hp1 := (mem_extFastDualImg_iff.mp
    ((bijOn_extFastDualStep m N n).mapsTo (affineSection_mem_extFastDualDom_iff.mpr hq))).1.1
  rw [affineFastDualStep_def, ← affineProj_youngConj hp1,
    ← affineProj_extFastStep (youngConj_mem_partSpace hp1),
    extFastStep_youngConj_extFastDualStep, affineYoungConj_eq_affineProj_youngConj]

/-- Affine Young duality: $\mathcal{Y}_A(q) \in \mathrm{Image}((\tilde{G}_n^*)^A) \iff
q \in \mathrm{Domain}(\tilde{G}_n^A)$ on $\tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineFastDualImg_iff (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineFastDualImg m N n ↔ q ∈ affineFastDom m N n := by
  rw [affineYoungConj_eq_affineProj_youngConj,
    affineProj_mem_affineFastDualImg_iff (youngConj_mem_partSpace (affineSection_mem_partSpace hq)),
    youngConj_mem_extFastDualImg_iff, affineSection_mem_extFastDom_iff]

/-- Affine Young duality: $\mathcal{Y}_A(q) \in \mathrm{Domain}((\tilde{G}_n^*)^A) \iff
q \in \mathrm{Image}(\tilde{G}_n^A)$ on $\tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineFastDualDom_iff (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineFastDualDom m N n ↔ q ∈ affineFastImg m N n := by
  rw [affineYoungConj_eq_affineProj_youngConj,
    affineProj_mem_affineFastDualDom_iff (youngConj_mem_partSpace (affineSection_mem_partSpace hq)),
    youngConj_mem_extFastDualDom_iff, affineSection_mem_extFastImg_iff]

private lemma bijOn_affineYoungConj_of_iff {A B : Set ((Fin m → ℝ) × (Fin m → ℝ))}
    (hA : A ⊆ affinePartSpace m N) (hB : B ⊆ affinePartSpace m N)
    (hAB : ∀ q ∈ affinePartSpace m N, affineYoungConj m N q ∈ B ↔ q ∈ A) :
    Set.BijOn (affineYoungConj m N) A B := by
  have hinv : ∀ q ∈ affinePartSpace m N, affineYoungConj m N (affineYoungConj m N q) = q :=
    fun q hq ↦ affineYoungConj_involutive (by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hq.2.1 j).le; linarith [hq.2.2])
  exact bijOn_of_inv_on (fun q hq ↦ (hAB q (hA hq)).mpr hq)
    (fun q hq ↦ (hAB _ (affineYoungConj_mem_affinePartSpace (hB hq))).mp (by rwa [hinv q (hB hq)]))
    (fun q hq ↦ hinv q (hA hq)) (fun q hq ↦ hinv q (hB hq))

private lemma iterate_extTriStepOne_mem_partSpace {k : ℕ}
    (hs : affineSection m N q ∈ extFastDom m N n) (hk : k ≤ n) :
    (extTriStepOne m)^[k] (affineSection m N q) ∈ partSpace m N := by
  have hdom := mem_extFastDom_iff.mp hs
  refine ⟨?_, fun i ↦ ?_, (iterate_sum_mul_extTriStepOne k _).trans hdom.1.1.2.2⟩
  · rw [extTriStepOne_iterate]; dsimp only
    by_cases hkn : k < n
    · exact (iterate_triStepOne_mem_triConeOne hdom.2 hkn).1
    · obtain rfl : k = n := by omega
      exact (iterate_triStepOne_mem_triConeZero hdom.2).1
  · rw [extTriStepOne_iterate]; dsimp only
    split_ifs
    · linarith [mul_nonneg (Nat.cast_nonneg k) (hdom.1.1.2.1 0).le, hdom.1.1.2.1 (Fin.last m)]
    · exact hdom.1.1.2.1 i

private lemma iterate_affineStepOne_eq_affineProj {k : ℕ}
    (hs : affineSection m N q ∈ extFastDom m N n) (hk : k ≤ n) :
    (affineStepOne m N)^[k] q = affineProj m ((extTriStepOne m)^[k] (affineSection m N q)) := by
  induction k with
  | zero => exact (affineProj_affineSection N q).symm
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        ← affineProj_extTriStepOne (iterate_extTriStepOne_mem_partSpace hs (by omega))]

/-- Factoring `affineFastStep m N n` on `affineFastDom m N n` as
$\tilde{T}_0^A \circ (\tilde{T}_1^A)^n$. -/
theorem affineFastStep_eq_comp_iterate (hq : q ∈ affineFastDom m N n) :
    affineFastStep m N n q = affineStepZero m N ((affineStepOne m N)^[n] q) := by
  have hs := affineSection_mem_extFastDom_iff.mpr hq
  rw [iterate_affineStepOne_eq_affineProj hs le_rfl,
    ← affineProj_extTriStepZero (iterate_extTriStepOne_mem_partSpace hs le_rfl),
    ← extFastStep_def, ← affineFastStep_def]

/-- On `affineFastDom m N n`, $(\tilde{T}^A)^{n + 1}$ equals $\tilde{G}_n^A$. -/
theorem affineFastStep_eq_iterate_affineTriMap (hq : q ∈ affineFastDom m N n) :
    (affineTriMap m N)^[n + 1] q = affineFastStep m N n q := by
  have hs := affineSection_mem_extFastDom_iff.mpr hq
  have hdom := mem_extFastDom_iff.mp hs
  have hiter : ∀ k ≤ n, (affineTriMap m N)^[k] q = (affineStepOne m N)^[k] q := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
          iterate_affineStepOne_eq_affineProj hs (by omega)]
        have hk1 : (extTriStepOne m)^[k] (affineSection m N q) ∈ extTriOne m N :=
          ⟨iterate_extTriStepOne_mem_partSpace hs (by omega), by
            rw [extTriStepOne_iterate]; exact iterate_triStepOne_mem_triConeOne hdom.2 (by omega)⟩
        exact affineTriMap_eq_affineStepOne_of_mem ((affineProj_mem_affineTriOne_iff hk1.1).mpr hk1)
  have hpn : (extTriStepOne m)^[n] (affineSection m N q) ∈ extTriZero m N :=
    ⟨iterate_extTriStepOne_mem_partSpace hs le_rfl,
      by rw [extTriStepOne_iterate]; exact iterate_triStepOne_mem_triConeZero hdom.2⟩
  rw [Function.iterate_succ_apply', hiter n le_rfl, affineFastStep_eq_comp_iterate hq,
    iterate_affineStepOne_eq_affineProj hs le_rfl,
    affineTriMap_eq_affineStepZero_of_mem ((affineProj_mem_affineTriZero_iff hpn.1).mpr hpn)]

/-- On `affineBaseFastDomain m n`, `(affineBaseTriMap m)^[n + 1]` equals
`affineBaseFastStep m n`. -/
theorem affineBaseFastStep_eq_iterate_affineBaseTriMap {t : Fin m → ℝ}
    (ht : t ∈ affineBaseFastDomain m n) :
    (affineBaseTriMap m)^[n + 1] t = affineBaseFastStep m n t := by
  let N₀ : ℝ := 2 + ∑ i, t i
  have hq₀ : (t, (fun _ ↦ (1 : ℝ))) ∈ affineFastDom m N₀ n :=
    ⟨⟨⟨ht.1, fun _ ↦ zero_lt_one, by simp [N₀]⟩, by simp [N₀]⟩, ht⟩
  have h := congrArg Prod.fst (affineFastStep_eq_iterate_affineTriMap hq₀)
  rwa [fst_iterate_affineTriMap, affineFastStep_fst] at h
end Membership

section Bijections
variable (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ)

/-- Bijection $\tilde{G}_n^A : \mathrm{Domain}(\tilde{G}_n^A) \to
\mathrm{Image}(\tilde{G}_n^A)$. -/
theorem bijOn_affineFastStep :
    Set.BijOn (affineFastStep m N n) (affineFastDom m N n) (affineFastImg m N n) :=
  bijOn_of_inv_on (fun _ ↦ affineFastStep_mem_affineFastImg)
    (fun _ ↦ affineFastStepInv_mem_affineFastDom)
    (fun _ ↦ affineFastStepInv_affineFastStep) (fun _ ↦ affineFastStep_affineFastStepInv)

/-- Bijection $(\tilde{G}_n^A)^{-1} : \mathrm{Image}(\tilde{G}_n^A) \to
\mathrm{Domain}(\tilde{G}_n^A)$. -/
theorem bijOn_affineFastStepInv :
    Set.BijOn (affineFastStepInv m N n) (affineFastImg m N n) (affineFastDom m N n) :=
  bijOn_of_inv_on (fun _ ↦ affineFastStepInv_mem_affineFastDom)
    (fun _ ↦ affineFastStep_mem_affineFastImg)
    (fun _ ↦ affineFastStep_affineFastStepInv) (fun _ ↦ affineFastStepInv_affineFastStep)

/-- Bijection $(\tilde{G}_n^*)^A : \mathrm{Domain}((\tilde{G}_n^*)^A) \to
\mathrm{Image}((\tilde{G}_n^*)^A)$. -/
theorem bijOn_affineFastDualStep :
    Set.BijOn (affineFastDualStep m N n) (affineFastDualDom m N n) (affineFastDualImg m N n) :=
  bijOn_of_inv_on (fun _ ↦ affineFastDualStep_mem_affineFastDualImg)
    (fun _ ↦ affineFastDualStepInv_mem_affineFastDualDom)
    (fun _ ↦ affineFastDualStepInv_affineFastDualStep)
    (fun _ ↦ affineFastDualStep_affineFastDualStepInv)

/-- Affine Young conjugation maps $\mathrm{Domain}(\tilde{G}_n^A)$ bijectively onto
$\mathrm{Image}((\tilde{G}_n^*)^A)$. -/
theorem bijOn_affineYoungConj_affineFastDom_affineFastDualImg :
    Set.BijOn (affineYoungConj m N) (affineFastDom m N n) (affineFastDualImg m N n) :=
  bijOn_affineYoungConj_of_iff (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.1)
    (fun _ hq ↦ affineYoungConj_mem_affineFastDualImg_iff hq)

/-- Affine Young conjugation maps $\mathrm{Image}(\tilde{G}_n^A)$ bijectively onto
$\mathrm{Domain}((\tilde{G}_n^*)^A)$. -/
theorem bijOn_affineYoungConj_affineFastImg_affineFastDualDom :
    Set.BijOn (affineYoungConj m N) (affineFastImg m N n) (affineFastDualDom m N n) :=
  bijOn_affineYoungConj_of_iff (fun _ h ↦ (affineFastImg_subset_affineNablaZero m N n h).1)
    (fun _ ↦ mem_affinePartSpace_of_mem_affineFastDualDom)
    (fun _ hq ↦ affineYoungConj_mem_affineFastDualDom_iff hq)
end Bijections

section OneDimRegions
variable {N : ℝ} {n : ℕ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)}

/-- Arnoux–Nogueira domain at $N = 1$, $m = 1$:
$\Sigma = \{(x, t) \in \mathbb{R}^2 : 0 < x < 1,\; 0 < t < 1 / (1 + x)\}$. -/
theorem mem_affineNablaZero_one_eq_arnouxNogueira :
    q ∈ affineNablaZero 1 1 ↔ 0 < q.1 0 ∧ q.1 0 < 1 ∧ 0 < q.2 0 ∧ q.2 0 < 1 / (1 + q.1 0) := by
  rw [mem_affineNablaZero_one_iff, mem_affinePartSpace_one_iff]
  exact ⟨fun ⟨⟨ht0, ht1, hu0, _⟩, hu⟩ ↦ ⟨ht0, ht1, hu0, hu⟩,
    fun ⟨ht0, ht1, hu0, hu⟩ ↦
      ⟨⟨ht0, ht1, hu0, by have := (lt_div_iff₀ (by linarith)).mp hu; nlinarith⟩, hu⟩⟩

/-- Explicit $m = 1$ boundary curves for $\mathrm{Domain}(\tilde{G}_n^A)$. -/
theorem mem_affineFastDom_one_iff :
    q ∈ affineFastDom 1 N n ↔ 1 / ((n : ℝ) + 2) < q.1 0 ∧ q.1 0 < 1 / ((n : ℝ) + 1) ∧
      0 < q.2 0 ∧ q.2 0 < N / (1 + q.1 0) := by
  rw [mem_affineFastDom_iff, mem_affineNablaZero_one_iff, mem_affinePartSpace_one_iff,
    mem_affineBaseFastDomain_iff, mem_affineSimplex_iff, affineIdxLast_one]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  refine ⟨fun ⟨⟨⟨_, _, hu0, _⟩, h1⟩, _, h2, h3⟩ ↦
      ⟨(div_lt_iff₀ hn2).mpr (by linarith), (lt_div_iff₀ hn1).mpr (by linarith), hu0, h1⟩,
    fun ⟨h1, h2, hu0, huN⟩ ↦ ?_⟩
  have ht0 : 0 < q.1 0 := lt_trans (div_pos zero_lt_one hn2) h1
  have ht1 : q.1 0 < 1 := lt_of_lt_of_le h2 (div_le_one_of_le₀ (by linarith) hn1.le)
  have := (lt_div_iff₀ (by linarith)).mp huN
  exact ⟨⟨⟨ht0, ht1, hu0, by nlinarith⟩, huN⟩,
    ⟨ht1, fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim, ht0⟩,
    by linarith [(lt_div_iff₀ hn1).mp h2], by linarith [(div_lt_iff₀ hn2).mp h1]⟩

/-- Explicit $m = 1$ boundary curves for $\mathrm{Image}(\tilde{G}_n^A)$. -/
theorem mem_affineFastImg_one_iff :
    q ∈ affineFastImg 1 N n ↔ 0 < q.1 0 ∧ q.1 0 < 1 ∧
      N / ((n : ℝ) + 2 + q.1 0) < q.2 0 ∧ q.2 0 < N / ((n : ℝ) + 1 + q.1 0) := by
  rw [mem_affineFastImg_one_raw_iff, mem_affinePartSpace_one_iff]
  refine ⟨fun ⟨⟨ht0, ht1, _, _⟩, h1, h2⟩ ↦
      ⟨ht0, ht1, (div_lt_iff₀ (by positivity)).mpr (by linarith),
        (lt_div_iff₀ (by positivity)).mpr (by linarith)⟩,
    fun ⟨ht0, ht1, hlo, hhi⟩ ↦ ?_⟩
  have hd1 : 0 < (n : ℝ) + 1 + q.1 0 := by positivity
  have hd2 : 0 < (n : ℝ) + 2 + q.1 0 := by positivity
  have hN : 0 < N := by
    have hm := mul_lt_mul_of_pos_right (hlo.trans hhi) (mul_pos hd2 hd1)
    field_simp at hm; nlinarith
  have hu0 : 0 < q.2 0 := lt_trans (div_pos hN hd2) hlo
  have := (lt_div_iff₀ hd1).mp hhi; have := (div_lt_iff₀ hd2).mp hlo
  exact ⟨⟨ht0, ht1, hu0, by linarith [mul_nonneg (Nat.cast_nonneg n) hu0.le]⟩,
    by linarith, by linarith⟩

/-- Explicit $m = 1$ boundary curves for $\mathrm{Domain}((\tilde{G}_n^*)^A)$. -/
theorem mem_affineFastDualDom_one_iff :
    q ∈ affineFastDualDom 1 N n ↔ ((n : ℝ) + 1) / ((n : ℝ) + 2) < q.1 0 ∧
      q.1 0 < ((n : ℝ) + 2) / ((n : ℝ) + 3) ∧ 0 < q.2 0 ∧ q.1 0 * q.2 0 < N := by
  rw [mem_affineFastDualDom_one_raw_iff, mem_affineTriZero_one_iff, mem_affinePartSpace_one_iff]
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  refine ⟨fun ⟨⟨⟨_, _, hu0, hN⟩, _⟩, h1, h2⟩ ↦
      ⟨(div_lt_iff₀ hn2).mpr (by linarith), (lt_div_iff₀ hn3).mpr (by linarith), hu0, hN⟩,
    fun ⟨h1, h2, hu0, hN⟩ ↦ ?_⟩
  have := (div_lt_iff₀ hn2).mp h1; have := (lt_div_iff₀ hn3).mp h2
  have hle : (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by norm_num) hn2]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht1 : q.1 0 < 1 := lt_of_lt_of_le h2 (div_le_one_of_le₀ (by linarith) hn3.le)
  exact ⟨⟨⟨by linarith, ht1, hu0, hN⟩, hle.trans_lt h1⟩, by linarith, by linarith⟩

/-- Explicit $m = 1$ boundary curves for $\mathrm{Image}((\tilde{G}_n^*)^A)$. -/
theorem mem_affineFastDualImg_one_iff :
    q ∈ affineFastDualImg 1 N n ↔ (1 / 2 : ℝ) < q.1 0 ∧ q.1 0 < 1 ∧
      (n : ℝ) * N / (1 + (n : ℝ) * q.1 0) < q.2 0 ∧
      q.2 0 < ((n : ℝ) + 1) * N / (1 + ((n : ℝ) + 1) * q.1 0) := by
  rw [mem_affineFastDualImg_iff, mem_affineTriZero_one_iff, mem_affinePartSpace_one_iff,
    affineIdxLast_one, Fin.sum_univ_one]
  refine ⟨fun ⟨⟨⟨ht0, ht1, _, _⟩, hhalf⟩, hlo, hhi⟩ ↦
      ⟨hhalf, ht1, (div_lt_iff₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).mpr (by linarith),
        (lt_div_iff₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).mpr (by linarith)⟩,
    fun ⟨hhalf, ht1, hlo, hhi⟩ ↦ ?_⟩
  have ht0 : 0 < q.1 0 := by linarith
  have hd1 : 0 < 1 + (n : ℝ) * q.1 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hd2 : 0 < 1 + ((n : ℝ) + 1) * q.1 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hN : 0 < N := by
    have hm := mul_lt_mul_of_pos_right (hlo.trans hhi) (mul_pos hd1 hd2)
    field_simp at hm; nlinarith
  have hu0 : 0 < q.2 0 := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hN.le) hd1.le) hlo
  have := (div_lt_iff₀ hd1).mp hlo; have := (lt_div_iff₀ hd2).mp hhi
  exact ⟨⟨⟨ht0, ht1, hu0, by nlinarith⟩, hhalf⟩, by linarith, by linarith⟩
end OneDimRegions
end AffineFastDomainsAndDuality

section GlobalAffineFastMap
section Defs
variable (m : ℕ) [NeZero m] (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ))

/-- The forward affine Gauss branch index. -/
noncomputable def affineFastIndex : ℕ := affineBaseFastIndex m q.1
lemma affineFastIndex_def : affineFastIndex m q = affineBaseFastIndex m q.1 := by rfl

/-- The global non-homogeneous Gauss natural extension $\tilde{G}^A$. -/
noncomputable def affineFastMap : (Fin m → ℝ) × (Fin m → ℝ) :=
  affineFastStep m N (affineFastIndex m q) q
lemma affineFastMap_def :
    affineFastMap m N q = affineFastStep m N (affineFastIndex m q) q := by rfl

/-- The inverse affine Gauss branch index. -/
noncomputable def affineFastInvIndex : ℕ := extFastInvIndex m (affineSection m N q)
lemma affineFastInvIndex_def :
    affineFastInvIndex m N q = extFastInvIndex m (affineSection m N q) := by rfl

/-- The global inverse affine Gauss natural extension $(\tilde{G}^A)^{-1}$. -/
noncomputable def affineFastMapInv : (Fin m → ℝ) × (Fin m → ℝ) :=
  affineFastStepInv m N (affineFastInvIndex m N q) q
lemma affineFastMapInv_def :
    affineFastMapInv m N q = affineFastStepInv m N (affineFastInvIndex m N q) q := by rfl

/-- The affine fast domains `affineFastDom m N n` are pairwise disjoint across $n$. -/
theorem pairwise_disjoint_affineFastDom :
    Pairwise fun n₁ n₂ ↦ Disjoint (affineFastDom m N n₁) (affineFastDom m N n₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    Set.disjoint_left.mp (pairwise_disjoint_affineBaseFastDomain m hne) h1.2 h2.2

/-- The affine fast images `affineFastImg m N n` are pairwise disjoint across $n$. -/
theorem pairwise_disjoint_affineFastImg :
    Pairwise fun n₁ n₂ ↦ Disjoint (affineFastImg m N n₁) (affineFastImg m N n₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    Set.disjoint_left.mp (pairwise_disjoint_extFastImg m N hne)
      (affineSection_mem_extFastImg_iff.mpr h1) (affineSection_mem_extFastImg_iff.mpr h2)

/-- Semiconjugacy: first-coordinate projection intertwines $\tilde{G}^A$ with $G^A$. -/
@[simp, grind =] theorem fst_affineFastMap :
    (affineFastMap m N q).1 = affineBaseFastMap m q.1 := by
  rw [affineFastMap_def, affineFastStep_fst, affineFastIndex_def, affineBaseFastMap_def]
end Defs

section Properties
variable {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ}
variable {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} {q : (Fin m → ℝ) × (Fin m → ℝ)}

/-- On $\mathrm{Domain}(\tilde{G}_n^A)$, the forward index equals $n$. -/
theorem affineFastIndex_eq_of_mem (hq : q ∈ affineFastDom m N n) : affineFastIndex m q = n :=
  affineBaseFastIndex_eq_of_mem hq.2

/-- On $\mathrm{Domain}(\tilde{G}_n^A)$, $\tilde{G}^A$ agrees with $\tilde{G}_n^A$. -/
theorem affineFastMap_eq_step_of_mem (hq : q ∈ affineFastDom m N n) :
    affineFastMap m N q = affineFastStep m N n q := by
  rw [affineFastMap_def, affineFastIndex_eq_of_mem hq]

/-- On $\mathrm{Image}(\tilde{G}_n^A)$, the inverse index equals $n$. -/
theorem affineFastInvIndex_eq_of_mem (hq : q ∈ affineFastImg m N n) :
    affineFastInvIndex m N q = n :=
  extFastInvIndex_eq_of_mem (affineSection_mem_extFastImg_iff.mpr hq)

/-- On $\mathrm{Image}(\tilde{G}_n^A)$, $(\tilde{G}^A)^{-1}$ agrees with $(\tilde{G}_n^A)^{-1}$. -/
theorem affineFastMapInv_eq_stepInv_of_mem (hq : q ∈ affineFastImg m N n) :
    affineFastMapInv m N q = affineFastStepInv m N n q := by
  rw [affineFastMapInv_def, affineFastInvIndex_eq_of_mem hq]

/-- Global intertwining $\pi \circ \tilde{G} = \tilde{G}^A \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extFastMap (hp : p ∈ partSpace m N) :
    affineProj m (extFastMap m p) = affineFastMap m N (affineProj m p) := by
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  have hidx : extFastIndex m p = affineFastIndex m (affineProj m p) := by
    rw [extFastIndex_def, fastTriIndex_def, affineFastIndex_def, affineBaseFastIndex_def]
    simp only [affineProj_fst, ← idx1_eq_succ_zero, ← Fin.succ_affineIdxLast]; congr 1; field_simp
  rw [extFastMap_def, affineProj_extFastStep hp, affineFastMap_def, hidx]

/-- Global inverse intertwining $\pi \circ \tilde{G}^{-1} = (\tilde{G}^A)^{-1} \circ \pi$ on
$\mathcal{P}_m(N)$. -/
theorem affineProj_extFastMapInv (hp : p ∈ partSpace m N) :
    affineProj m (extFastMapInv m p) = affineFastMapInv m N (affineProj m p) := by
  have hp0 : 0 < p.1 0 := triCone_pos hp.1 0
  have hidx : extFastInvIndex m p = affineFastInvIndex m N (affineProj m p) := by
    rw [affineFastInvIndex_def, affineSection_affineProj hp, extFastInvIndex_def,
      extFastInvIndex_def, teichNorm_def]
    split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul]
    · congr 1; field_simp
    · congr 2; field_simp
  rw [extFastMapInv_def, affineProj_extFastStepInv hp, affineFastMapInv_def, hidx]

/-- Left-inverse identity on $\bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$. -/
theorem affineFastMapInv_affineFastMap (hq : q ∈ ⋃ n, affineFastDom m N n) :
    affineFastMapInv m N (affineFastMap m N q) = q := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  rw [affineFastMap_eq_step_of_mem hn,
    affineFastMapInv_eq_stepInv_of_mem (affineFastStep_mem_affineFastImg hn),
    affineFastStepInv_affineFastStep hn]

/-- Right-inverse identity on $\bigcup_n \mathrm{Image}(\tilde{G}_n^A)$. -/
theorem affineFastMap_affineFastMapInv (hq : q ∈ ⋃ n, affineFastImg m N n) :
    affineFastMap m N (affineFastMapInv m N q) = q := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  rw [affineFastMapInv_eq_stepInv_of_mem hn,
    affineFastMap_eq_step_of_mem (affineFastStepInv_mem_affineFastDom hn),
    affineFastStep_affineFastStepInv hn]
end Properties

section GlobalExplicit
variable (m : ℕ) [NeZero m]

/-- Global bijection $\tilde{G}^A : \bigcup_n \mathrm{Domain}(\tilde{G}_n^A) \to
\bigcup_n \mathrm{Image}(\tilde{G}_n^A)$. -/
theorem bijOn_affineFastMap (N : ℝ) :
    Set.BijOn (affineFastMap m N) (⋃ n, affineFastDom m N n) (⋃ n, affineFastImg m N n) :=
  bijOn_of_inv_on
    (fun _ hq ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      Set.mem_iUnion.mpr ⟨n, affineFastMap_eq_step_of_mem hn ▸ affineFastStep_mem_affineFastImg hn⟩)
    (fun _ hq ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      Set.mem_iUnion.mpr
        ⟨n, affineFastMapInv_eq_stepInv_of_mem hn ▸ affineFastStepInv_mem_affineFastDom hn⟩)
    (fun _ ↦ affineFastMapInv_affineFastMap) (fun _ ↦ affineFastMap_affineFastMapInv)

/-- Global inverse bijection $(\tilde{G}^A)^{-1} : \bigcup_n \mathrm{Image}(\tilde{G}_n^A) \to
\bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$. -/
theorem bijOn_affineFastMapInv (N : ℝ) :
    Set.BijOn (affineFastMapInv m N) (⋃ n, affineFastImg m N n) (⋃ n, affineFastDom m N n) :=
  bijOn_of_inv_on
    (fun _ hq ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      Set.mem_iUnion.mpr
        ⟨n, affineFastMapInv_eq_stepInv_of_mem hn ▸ affineFastStepInv_mem_affineFastDom hn⟩)
    (fun _ hq ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      Set.mem_iUnion.mpr ⟨n, affineFastMap_eq_step_of_mem hn ▸ affineFastStep_mem_affineFastImg hn⟩)
    (fun _ ↦ affineFastMap_affineFastMapInv) (fun _ ↦ affineFastMapInv_affineFastMap)

/-- Global Arnoux–Nogueira natural extension formula for $m = 1$, $N = 1$ on
$\bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$:
$\tilde{G}^A(x, t) = (1 / x - \lfloor 1 / x \rfloor, x - x^2 t)$. -/
theorem affineFastMap_one_N_one_apply {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)}
    (hq : q ∈ ⋃ n, affineFastDom 1 1 n) :
    affineFastMap 1 1 q =
      (fun _ ↦ 1 / q.1 0 - (⌊1 / q.1 0⌋₊ : ℝ), fun _ ↦ q.1 0 - (q.1 0) ^ 2 * q.2 0) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> rw [Subsingleton.elim i 0]
  · rw [fst_affineFastMap, affineBaseFastMap_one_apply hn.2]
  · rw [affineFastMap_eq_step_of_mem hn, affineFastStep_one_N_one_snd]

/-- For $m = 1$, $N = 1$, the union $\bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$ is the
Arnoux–Nogueira domain $\Sigma = \tilde{\nabla}_0^A(1)$ minus the vertical lines
$x = 1 / (n + 1)$. -/
theorem mem_iUnion_affineFastDom_one_N_one_iff {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ ⋃ n, affineFastDom 1 1 n ↔
      q ∈ affineNablaZero 1 1 ∧ ∀ n : ℕ, q.1 0 ≠ 1 / ((n : ℝ) + 1) := by
  simp only [Set.mem_iUnion, mem_affineFastDom_one_iff, mem_affineNablaZero_one_eq_arnouxNogueira]
  refine ⟨fun ⟨n, hlo, hhi, hu0, hu1⟩ ↦ ⟨⟨lt_trans (by positivity) hlo,
      lt_of_lt_of_le hhi (div_le_one_of_le₀ (by linarith) (by positivity)), hu0, hu1⟩,
      fun k heq ↦ ?_⟩,
    fun ⟨⟨hx0, hx1, hu0, hu1⟩, hne⟩ ↦ ?_⟩
  · rw [heq, one_div_lt_one_div (by positivity) (by positivity)] at hlo hhi
    have hlt : n < k := by exact_mod_cast (by linarith : (n : ℝ) < k)
    have hgt : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ) + 1)
    omega
  · obtain ⟨n, hn⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr ((one_lt_div hx0).mpr hx1).le).ne'
    have hle : ((n : ℝ) + 1) ≤ 1 / q.1 0 := by
      have := Nat.floor_le (div_pos one_pos hx0).le
      rw [hn, Nat.cast_succ] at this; exact this
    have hlt : 1 / q.1 0 < ((n : ℝ) + 2) := by
      have := Nat.lt_floor_add_one (1 / q.1 0)
      rw [hn, Nat.cast_succ] at this; linarith
    have hne' : ((n : ℝ) + 1) ≠ 1 / q.1 0 := fun heq ↦
      hne n (eq_one_div_of_mul_eq_one_left (by rw [heq]; field_simp))
    have h1 : ((n : ℝ) + 1) < 1 / q.1 0 := lt_of_le_of_ne hle hne'
    exact ⟨n, (one_div_lt hx0 (by positivity)).mp hlt, (lt_one_div (by positivity) hx0).mp h1,
      hu0, hu1⟩

/-- Non-vacuity: `affineFastDom m N n` is nonempty for $m \ge 1$, $N > 0$, $n \in \mathbb{N}$. -/
theorem nonempty_affineFastDom {N : ℝ} (hN : 0 < N) (n : ℕ) : (affineFastDom m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastDom m hN n
  ⟨affineProj m p, (affineProj_mem_affineFastDom_iff (mem_extFastDom_iff.mp hp).1.1).mpr hp⟩

/-- Non-vacuity: `affineFastImg m N n` is nonempty for $m \ge 1$, $N > 0$, $n \in \mathbb{N}$. -/
theorem nonempty_affineFastImg {N : ℝ} (hN : 0 < N) (n : ℕ) : (affineFastImg m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastImg m hN n
  ⟨affineProj m p,
    (affineProj_mem_affineFastImg_iff (extFastImg_subset_extNablaZero m N n hp).1).mpr hp⟩

/-- Non-vacuity: `affineFastDualDom m N n` is nonempty for $m \ge 1$, $N > 0$,
$n \in \mathbb{N}$. -/
theorem nonempty_affineFastDualDom {N : ℝ} (hN : 0 < N) (n : ℕ) :
    (affineFastDualDom m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastDualDom m hN n
  ⟨affineProj m p,
    (affineProj_mem_affineFastDualDom_iff (mem_partSpace_of_mem_extFastDualDom hp)).mpr hp⟩

/-- Non-vacuity: `affineFastDualImg m N n` is nonempty for $m \ge 1$, $N > 0$,
$n \in \mathbb{N}$. -/
theorem nonempty_affineFastDualImg {N : ℝ} (hN : 0 < N) (n : ℕ) :
    (affineFastDualImg m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastDualImg m hN n
  ⟨affineProj m p,
    (affineProj_mem_affineFastDualImg_iff (mem_extFastDualImg_iff.mp hp).1.1).mpr hp⟩
end GlobalExplicit

/-- Counterexample showing the $m \ge 2$ formula with denominator $t_1 - n(1 - t_m)$ and last
numerator $1 - t_m$ disagrees with $(\tilde{G}_n^*)^A = \pi \circ \tilde{G}_n^* \circ s_N$ on
`affineFastDualDom 2 20 1`. -/
theorem affineFastDualStep_sourceFormula_counterexample :
    let q : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![5 / 7, 5 / 14], ![1, 1])
    q ∈ affineFastDualDom 2 20 1 ∧
      (affineFastDualStep 2 20 1 q).1 0 ≠ q.1 1 / (q.1 0 - (1 : ℝ) * (1 - q.1 1)) ∧
      (affineFastDualStep 2 20 1 q).1 1 ≠ (1 - q.1 1) / (q.1 0 - (1 : ℝ) * (1 - q.1 1)) := by
  intro q
  have hpart : q ∈ affinePartSpace 2 20 := by
    rw [mem_affinePartSpace_iff, mem_affineSimplex_iff_succ, affineIdxLast_def]
    refine ⟨⟨by norm_num [q], fun i hi ↦ ?_, by norm_num [q]⟩,
      fun i ↦ by fin_cases i <;> norm_num [q], by simp [q, Fin.sum_univ_two]; norm_num⟩
    fin_cases i
    · norm_num [q]
    · simp at hi
  have hdom : q ∈ affineFastDualDom 2 20 1 := by
    rw [mem_affineFastDualDom_of_two_le (le_refl 2)]
    exact ⟨⟨hpart, hpart.1, by norm_num [q, affineIdxLast_def]⟩, by norm_num [q], by norm_num [q]⟩
  exact ⟨hdom, by simp [q]; norm_num, by simp [q]; norm_num⟩

/-- Counterexample showing the $m = 1$ second coordinate with factor $(N - t u) + u$ disagrees
with $(\tilde{G}_0^*)^A$ on `affineFastDualDom 1 4 0` and violates $t' u' < N$. -/
theorem affineFastDualStep_one_sourceFormula_counterexample :
    let q : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 3 / 5, fun _ ↦ 5 / 3)
    let u' : ℝ := ((4 - q.1 0 * q.2 0) + q.2 0) * ((0 + 1 : ℝ) * (4 - q.1 0 * q.2 0) + 0 * q.2 0)
    q ∈ affineFastDualDom 1 4 0 ∧
      (affineFastDualStep 1 4 0 q).2 0 ≠ u' ∧ (4 : ℝ) ≤ (affineFastDualStep 1 4 0 q).1 0 * u' := by
  intro q u'
  have hdom : q ∈ affineFastDualDom 1 4 0 := by rw [mem_affineFastDualDom_one_iff]; norm_num [q]
  rw [affineFastDualStep_one_apply]
  refine ⟨hdom, ?_, ?_⟩ <;> norm_num [q, u']
end GlobalAffineFastMap

attribute [nolint defsWithUnderscore]
  affineBaseFastDomain affineBaseFastIndex affineBaseFastStep affineBaseFastMap affineFastDom
  affineFastImg affineFastDualDom affineFastDualImg affineFastStep affineFastDualStep
  affineFastStepInv affineFastDualStepInv affineFastIndex affineFastInvIndex affineFastMap
  affineFastMapInv

end Papers.arxiv_2606_28014
