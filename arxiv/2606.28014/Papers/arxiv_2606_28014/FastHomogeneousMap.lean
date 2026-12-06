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

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2606_28014.YoungSymmetry

/-!
# The Homogeneous Fast Extended Triangle Map

Formalization of Section 9.1 of Joe Fox and Thomas Garrity, *The Natural Extension for the
Triangle Map (a Multi-dimensional Continued Fraction) with An Internal Symmetry from Young
Conjugation* (`arXiv:2606.28014v2`, `Garrity-Fox_Tree_Structure.tex`, lines 1638–1721).

## Main declarations

- **Base fast map**: `triStepOne_iterate`, `fastTriStep`, `fastTriDomain`,
  `mem_fastTriDomain_one_iff`, `fastTriStep_mem_triCone`, `fastTriStep_eq_iterate_triMap`,
  `pairwise_disjoint_fastTriDomain`, `fastTriIndex`, `fastTriMap`.
- **Extended fast steps & Young intertwining**: `extTriStepOne_iterate`,
  `extTriStepOneInv_iterate`, `extFastStep`, `extFastStepInv`, `extFastDualStep`,
  `extFastDualStepInv`, `youngConj_extFastStep`, `youngConj_extFastDualStep`,
  `extFastDualStep_youngConj_extFastStep`, `extFastStep_youngConj_extFastDualStep`.
- **Domains, images & Proposition 9.1**: `extFastDom`, `extFastImg`, `extFastDualDom`,
  `extFastDualImg`, `bijOn_youngConj_extFastDom_extFastDualImg`,
  `bijOn_youngConj_extFastImg_extFastDualDom`, `bijOn_extFastStep`, `bijOn_extFastDualStep`,
  `pairwise_disjoint_extFastDom`, `pairwise_disjoint_extFastImg`.
- **Global fast map (Definition 9.2), non-vacuity & source-formula notes**: `extFastIndex`,
  `extFastMap`, `extFastInvIndex`, `extFastMapInv`, `bijOn_extFastMap`, `fst_extFastMap`,
  `nonempty_extFastDom`, `extFastDualStep_sourceFormula_counterexample`,
  `extFastDom_one_sourceFormula_counterexample`.

## Source correspondence & formalization notes

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Section 9.1, lines 1638–1721):
- Lines 1643–1700: $\tilde{G}_n = \tilde{T}_0 \circ \tilde{T}_1^n$,
  $\tilde{G}_n^* = \tilde{T}_1^n \circ \tilde{T}_0$,
  $\mathcal{Y} = \tilde{G}_n^* \circ \mathcal{Y} \circ \tilde{G}_n$, and domains/images ($m > 1$
  and $m = 1$).
- Proposition 9.1 (lines 1704–1711) and Definition 9.2 (lines 1714–1721): Young bijections and
  global Gauss natural extension $\tilde{G}$.
- Note (line 1667): $\tilde{G}_n^*$ prints $\lambda_1 - n(\lambda_0 - \lambda_m)$ instead of
  $(n + 1)\lambda_1 - n\lambda_0$ (`extFastDualStep_fst_zero`,
  `extFastDualStep_sourceFormula_counterexample`).
- Note (line 1682): for $m = 1$, prints $\lambda_0 - \lambda_1 - (n + 2)\lambda_m < 0$ instead
  of $\lambda_0 - (n + 2)\lambda_1 < 0$ (`mem_extFastDom_one_iff`,
  `extFastDom_one_sourceFormula_counterexample`).
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators

private lemma last_ne_zero (m : ℕ) [NeZero m] : Fin.last m ≠ 0 := by
  simp [Fin.ext_iff, NeZero.ne m]
private lemma castSucc_ne_zero_of_ne {m : ℕ} [NeZero m] {i : Fin m} (hi : i ≠ 0) :
    i.castSucc ≠ 0 := fun heq ↦ hi (Fin.ext (by simpa using congrArg Fin.val heq))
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
private lemma iterate_cancel {α : Type*} {f g : α → α} (h : ∀ x, f (g x) = x) (n : ℕ) (x : α) :
    f^[n] (g^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h, ih]
private lemma iterate_preserves {α β : Type*} {f : α → α} {φ : α → β} (h : ∀ x, φ (f x) = φ x)
    (n : ℕ) (x : α) : φ (f^[n] x) = φ x := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', h, ih]
private lemma iterate_comm {α : Type*} {f g h : α → α} (hc : ∀ x, h (f x) = g (h x)) (n : ℕ)
    (x : α) : h (f^[n] x) = g^[n] (h x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, ih]
private lemma bijOn_of_inv {α : Type*} {f g : α → α} {A B : Set α}
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : Set.BijOn f A B :=
  ⟨hf, fun _ _ _ _ h ↦ by simpa [hgf] using congrArg g h, fun y hy ↦ ⟨g y, hg y hy, hfg y⟩⟩

section BaseFastMap

section Explicit
variable (m : ℕ) [NeZero m] (n : ℕ) (lam : Fin (m + 1) → ℝ)

/-- Closed form for the $n$-fold iterate of `triStepOne m` when $m \ge 1$. -/
theorem triStepOne_iterate :
    (triStepOne m)^[n] lam =
      fun i ↦ if i = 0 then lam 0 - (n : ℝ) * lam (Fin.last m) else lam i := by
  induction n with
  | zero => ext i; by_cases hi : i = 0 <;> simp [hi]
  | succ n ih =>
      ext i; rw [Function.iterate_succ_apply', ih, triStepOne_apply]
      by_cases hi : i = 0
      · subst hi; simp [last_ne_zero m]; ring
      · simp [hi]

/-- The $n$-th fast (Gauss) homogeneous branch $G_n = T_0 \circ T_1^n$ on $\mathbb{R}^{m+1}$. -/
def fastTriStep : Fin (m + 1) → ℝ := triStepZero m ((triStepOne m)^[n] lam)
lemma fastTriStep_def : fastTriStep m n lam = triStepZero m ((triStepOne m)^[n] lam) := by rfl
@[simp, grind =] lemma fastTriStep_castSucc (j : Fin m) :
    fastTriStep m n lam j.castSucc = lam j.succ := by
  rw [fastTriStep_def, triStepZero_castSucc, triStepOne_iterate]; simp [Fin.succ_ne_zero j]
@[simp, grind =] lemma fastTriStep_last :
    fastTriStep m n lam (Fin.last m) = lam 0 - lam (idx1 m) - (n : ℝ) * lam (Fin.last m) := by
  rw [fastTriStep_def, triStepZero_last, triStepOne_iterate]
  simp only [ite_true, idx1_ne_zero m, ite_false]; ring
lemma fastTriStep_zero : fastTriStep m n lam 0 = lam (idx1 m) := by
  rw [← Fin.castSucc_zero', fastTriStep_castSucc, ← idx1_eq_succ_zero]

/-- The $n$-th homogeneous fast domain
$\{\lambda \in \triangle(m) : \lambda_0 - \lambda_1 - n\lambda_m > 0 >
\lambda_0 - \lambda_1 - (n + 1)\lambda_m\}$. -/
def fastTriDomain : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m | 0 < lam 0 - lam (idx1 m) - (n : ℝ) * lam (Fin.last m) ∧
    lam 0 - lam (idx1 m) - ((n : ℝ) + 1) * lam (Fin.last m) < 0}
lemma fastTriDomain_def :
    fastTriDomain m n = {lam ∈ triCone m | 0 < lam 0 - lam (idx1 m) - (n : ℝ) * lam (Fin.last m) ∧
      lam 0 - lam (idx1 m) - ((n : ℝ) + 1) * lam (Fin.last m) < 0} := by rfl

/-- The Gauss acceleration index $\lfloor (\lambda_0 - \lambda_1) / \lambda_m \rfloor$. -/
noncomputable def fastTriIndex : ℕ := ⌊(lam 0 - lam (idx1 m)) / lam (Fin.last m)⌋₊
lemma fastTriIndex_def :
    fastTriIndex m lam = ⌊(lam 0 - lam (idx1 m)) / lam (Fin.last m)⌋₊ := by rfl

/-- The global homogeneous fast (Gauss) triangle map $G$ on $\mathbb{R}^{m+1}$. -/
noncomputable def fastTriMap : Fin (m + 1) → ℝ := fastTriStep m (fastTriIndex m lam) lam
lemma fastTriMap_def : fastTriMap m lam = fastTriStep m (fastTriIndex m lam) lam := by rfl

/-- The fast domains `fastTriDomain m n` are pairwise disjoint across $n \in \mathbb{N}$. -/
theorem pairwise_disjoint_fastTriDomain :
    Pairwise fun n₁ n₂ ↦ Disjoint (fastTriDomain m n₁) (fastTriDomain m n₂) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun lam h1 h2 ↦
    disjoint_of_interval_bounds (lam 0 - lam (idx1 m)) h1.1.2 hne
      (by linarith [h1.2.1]) (by linarith [h1.2.2]) (by linarith [h2.2.1]) (by linarith [h2.2.2])

end Explicit

section Implicit
variable {m : ℕ} [NeZero m] {n r : ℕ} {lam : Fin (m + 1) → ℝ}

@[simp, grind =] lemma mem_fastTriDomain_iff :
    lam ∈ fastTriDomain m n ↔ lam ∈ triCone m ∧
      0 < lam 0 - lam (idx1 m) - (n : ℝ) * lam (Fin.last m) ∧
      lam 0 - lam (idx1 m) - ((n : ℝ) + 1) * lam (Fin.last m) < 0 := by rfl

/-- Exact characterization of `fastTriDomain 1 n` in dimension $m = 1$. -/
theorem mem_fastTriDomain_one_iff {lam : Fin 2 → ℝ} :
    lam ∈ fastTriDomain 1 n ↔ lam ∈ triCone 1 ∧ 0 < lam 0 - ((n : ℝ) + 1) * lam (Fin.last 1) ∧
      lam 0 - ((n : ℝ) + 2) * lam (Fin.last 1) < 0 := by
  rw [mem_fastTriDomain_iff, idx1_one]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma iterate_triStepOne_mem_triCone_of_le (h : lam ∈ fastTriDomain m n) (hr : r ≤ n) :
    (triStepOne m)^[r] lam ∈ triCone m := by
  rw [triStepOne_iterate, mem_triCone_iff_succ]
  have := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ n by exact_mod_cast hr) h.1.2.le
  refine ⟨fun i ↦ ?_, by simpa [last_ne_zero m] using h.1.2⟩
  rw [ite_eq_right_iff.mpr fun hc ↦ (Fin.succ_ne_zero i hc).elim]
  by_cases hi : i = 0
  · subst hi; simp only [Fin.castSucc_zero', ite_true, ← idx1_eq_succ_zero]; linarith [h.2.1]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (castSucc_ne_zero_of_ne hi hc).elim]
    exact h.1.1 Fin.castSucc_lt_succ

/-- For `lam ∈ fastTriDomain m n` and $r < n$, $T_1^r(\lambda) \in \triangle_1(m)$. -/
theorem iterate_triStepOne_mem_triConeOne (h : lam ∈ fastTriDomain m n) (hr : r < n) :
    (triStepOne m)^[r] lam ∈ triConeOne m := by
  refine ⟨iterate_triStepOne_mem_triCone_of_le h hr.le, ?_⟩
  have := mul_le_mul_of_nonneg_right (show (r : ℝ) + 1 ≤ n by exact_mod_cast hr) h.1.2.le
  rw [triStepOne_iterate]; simp only [idx1_ne_zero m, last_ne_zero m, ite_false, ite_true]
  linarith [h.2.1]

/-- For `lam ∈ fastTriDomain m n`, $T_1^n(\lambda) \in \triangle_0(m)$. -/
theorem iterate_triStepOne_mem_triConeZero (h : lam ∈ fastTriDomain m n) :
    (triStepOne m)^[n] lam ∈ triConeZero m := by
  refine ⟨iterate_triStepOne_mem_triCone_of_le h le_rfl, ?_⟩
  rw [triStepOne_iterate]; simp only [idx1_ne_zero m, last_ne_zero m, ite_false, ite_true]
  linarith [h.2.2]

/-- `fastTriStep m n` maps `fastTriDomain m n` into `triCone m`. -/
theorem fastTriStep_mem_triCone (h : lam ∈ fastTriDomain m n) :
    fastTriStep m n lam ∈ triCone m :=
  triStepZero_mem_triCone (iterate_triStepOne_mem_triConeZero h)

/-- On `fastTriDomain m n`, `(triMap m)^[n + 1]` equals `fastTriStep m n`. -/
theorem fastTriStep_eq_iterate_triMap (h : lam ∈ fastTriDomain m n) :
    (triMap m)^[n + 1] lam = fastTriStep m n lam := by
  have hiter : ∀ r ≤ n, (triMap m)^[r] lam = (triStepOne m)^[r] lam := fun r hr ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hr),
          triMap_eq_triStepOne_of_mem (iterate_triStepOne_mem_triConeOne h hr)]
  rw [Function.iterate_succ_apply', hiter n le_rfl,
    triMap_eq_triStepZero_of_mem (iterate_triStepOne_mem_triConeZero h), fastTriStep_def]

/-- On `fastTriDomain m n`, the acceleration index equals $n$. -/
theorem fastTriIndex_eq_of_mem (h : lam ∈ fastTriDomain m n) : fastTriIndex m lam = n := by
  rw [fastTriIndex_def]; exact floor_eq_of_bounds h.1.2 (by linarith [h.2.1]) (by linarith [h.2.2])

/-- On `fastTriDomain m n`, `fastTriMap m` agrees with `fastTriStep m n`. -/
theorem fastTriMap_eq_fastTriStep_of_mem (h : lam ∈ fastTriDomain m n) :
    fastTriMap m lam = fastTriStep m n lam := by rw [fastTriMap_def, fastTriIndex_eq_of_mem h]

/-- On `fastTriDomain m n`, `fastTriMap m` equals `(triMap m)^[n + 1]`. -/
theorem fastTriMap_eq_iterate_triMap_of_mem (h : lam ∈ fastTriDomain m n) :
    fastTriMap m lam = (triMap m)^[n + 1] lam := by
  rw [fastTriMap_eq_fastTriStep_of_mem h, fastTriStep_eq_iterate_triMap h]

end Implicit
end BaseFastMap

section ExtendedFastSteps

section Explicit
variable (m : ℕ) [NeZero m] (n : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))

/-- Closed form for the $n$-fold iterate of `extTriStepOne m` when $m \ge 1$. -/
theorem extTriStepOne_iterate :
    (extTriStepOne m)^[n] p = ((triStepOne m)^[n] p.1,
      fun i ↦ if i = Fin.last m then (n : ℝ) * p.2 0 + p.2 (Fin.last m) else p.2 i) := by
  induction n with
  | zero => exact Prod.ext rfl (funext fun i ↦ by by_cases hi : i = Fin.last m <;> simp [hi])
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      refine Prod.ext rfl (funext fun i ↦ ?_); rw [extTriStepOne_snd_apply]
      by_cases hi : i = Fin.last m
      · subst hi; simp [(last_ne_zero m).symm]; ring
      · simp [hi]

/-- Closed form for the $n$-fold iterate of `extTriStepOneInv m` when $m \ge 1$. -/
theorem extTriStepOneInv_iterate :
    (extTriStepOneInv m)^[n] p =
      (fun i ↦ if i = 0 then p.1 0 + (n : ℝ) * p.1 (Fin.last m) else p.1 i,
       fun i ↦ if i = Fin.last m then p.2 (Fin.last m) - (n : ℝ) * p.2 0 else p.2 i) := by
  induction n with
  | zero =>
      exact Prod.ext (funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi])
        (funext fun i ↦ by by_cases hi : i = Fin.last m <;> simp [hi])
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · rw [extTriStepOneInv_fst_apply]
        by_cases hi : i = 0
        · subst hi; simp [last_ne_zero m]; ring
        · simp [hi]
      · rw [extTriStepOneInv_snd_apply]
        by_cases hi : i = Fin.last m
        · subst hi; simp [(last_ne_zero m).symm]; ring
        · simp [hi]

/-- The $n$-th extended fast branch $\tilde{G}_n = \tilde{T}_0 \circ \tilde{T}_1^n$. -/
def extFastStep : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  extTriStepZero m ((extTriStepOne m)^[n] p)
lemma extFastStep_def : extFastStep m n p = extTriStepZero m ((extTriStepOne m)^[n] p) := by rfl
@[simp, grind =] lemma extFastStep_fst : (extFastStep m n p).1 = fastTriStep m n p.1 := by
  rw [extFastStep_def, extTriStepZero_fst, extTriStepOne_iterate, fastTriStep_def]
@[simp, grind =] lemma extFastStep_snd_last : (extFastStep m n p).2 (Fin.last m) = p.2 0 := by
  rw [extFastStep_def, extTriStepZero_snd_last, extTriStepOne_iterate]; simp [(last_ne_zero m).symm]
@[simp, grind =] lemma extFastStep_snd_castSucc (j : Fin m) :
    (extFastStep m n p).2 j.castSucc = if j = 0 then p.2 0 +
      if idx1 m = Fin.last m then (n : ℝ) * p.2 0 + p.2 (Fin.last m) else p.2 (idx1 m)
      else if j.succ = Fin.last m then (n : ℝ) * p.2 0 + p.2 (Fin.last m) else p.2 j.succ := by
  rw [extFastStep_def, extTriStepZero_snd_castSucc, extTriStepOne_iterate]
  dsimp only; simp [(last_ne_zero m).symm]

/-- The global inverse $\tilde{G}_n^{-1} = (\tilde{T}_1^{-1})^n \circ \tilde{T}_0^{-1}$. -/
def extFastStepInv : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (extTriStepOneInv m)^[n] (extTriStepZeroInv m p)
lemma extFastStepInv_def :
    extFastStepInv m n p = (extTriStepOneInv m)^[n] (extTriStepZeroInv m p) := by rfl
@[simp, grind =] lemma extFastStepInv_fst_zero :
    (extFastStepInv m n p).1 0 =
      p.1 0 + p.1 (Fin.last m) + (n : ℝ) * p.1 (affineIdxLast m).castSucc := by
  rw [extFastStepInv_def, extTriStepOneInv_iterate]; simp [← Fin.succ_affineIdxLast]
@[simp, grind =] lemma extFastStepInv_fst_succ (j : Fin m) :
    (extFastStepInv m n p).1 j.succ = p.1 j.castSucc := by
  rw [extFastStepInv_def, extTriStepOneInv_iterate]; simp [Fin.succ_ne_zero j]
@[simp, grind =] lemma extFastStepInv_snd_zero :
    (extFastStepInv m n p).2 0 = p.2 (Fin.last m) := by
  rw [extFastStepInv_def, extTriStepOneInv_iterate]; simp [(last_ne_zero m).symm]

/-- The $n$-th dual extended fast branch $\tilde{G}_n^* = \tilde{T}_1^n \circ \tilde{T}_0$. -/
def extFastDualStep : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (extTriStepOne m)^[n] (extTriStepZero m p)
lemma extFastDualStep_def :
    extFastDualStep m n p = (extTriStepOne m)^[n] (extTriStepZero m p) := by rfl
@[simp, grind =] lemma extFastDualStep_fst_zero :
    (extFastDualStep m n p).1 0 = ((n : ℝ) + 1) * p.1 (idx1 m) - (n : ℝ) * p.1 0 := by
  rw [extFastDualStep_def, extTriStepOne_iterate, triStepOne_iterate]
  simp only [ite_true, extTriStepZero_fst, triStepZero_zero, triStepZero_last]; ring
lemma extFastDualStep_fst_castSucc_of_ne {j : Fin m} (hj : j ≠ 0) :
    (extFastDualStep m n p).1 j.castSucc = p.1 j.succ := by
  rw [extFastDualStep_def, extTriStepOne_iterate, triStepOne_iterate]
  simp [castSucc_ne_zero_of_ne hj]
@[simp, grind =] lemma extFastDualStep_fst_last :
    (extFastDualStep m n p).1 (Fin.last m) = p.1 0 - p.1 (idx1 m) := by
  rw [extFastDualStep_def, extTriStepOne_iterate, triStepOne_iterate]; simp [last_ne_zero m]
@[simp, grind =] lemma extFastDualStep_snd_last :
    (extFastDualStep m n p).2 (Fin.last m) = ((n : ℝ) + 1) * p.2 0 + (n : ℝ) * p.2 (idx1 m) := by
  rw [extFastDualStep_def, extTriStepOne_iterate]
  simp only [ite_true, extTriStepZero_snd_zero, extTriStepZero_snd_last]; ring
@[simp, grind =] lemma extFastDualStep_snd_castSucc (j : Fin m) :
    (extFastDualStep m n p).2 j.castSucc =
      if j = 0 then p.2 0 + p.2 (idx1 m) else p.2 j.succ := by
  rw [extFastDualStep_def, extTriStepOne_iterate]; simp [Fin.castSucc_ne_last j]

/-- The global inverse $(\tilde{G}_n^*)^{-1} = \tilde{T}_0^{-1} \circ (\tilde{T}_1^{-1})^n$. -/
def extFastDualStepInv : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  extTriStepZeroInv m ((extTriStepOneInv m)^[n] p)
lemma extFastDualStepInv_def :
    extFastDualStepInv m n p = extTriStepZeroInv m ((extTriStepOneInv m)^[n] p) := by rfl

/-- Left-inverse identity $\tilde{G}_n^{-1} \circ \tilde{G}_n = \mathrm{id}$. -/
@[simp] theorem extFastStepInv_extFastStep : extFastStepInv m n (extFastStep m n p) = p := by
  rw [extFastStepInv_def, extFastStep_def, extTriStepZeroInv_extTriStepZero,
    iterate_cancel (fun x ↦ extTriStepOneInv_extTriStepOne x)]

/-- Right-inverse identity $\tilde{G}_n \circ \tilde{G}_n^{-1} = \mathrm{id}$. -/
@[simp] theorem extFastStep_extFastStepInv : extFastStep m n (extFastStepInv m n p) = p := by
  rw [extFastStep_def, extFastStepInv_def,
    iterate_cancel (fun x ↦ extTriStepOne_extTriStepOneInv x), extTriStepZero_extTriStepZeroInv]

/-- Left-inverse identity $(\tilde{G}_n^*)^{-1} \circ \tilde{G}_n^* = \mathrm{id}$. -/
@[simp] theorem extFastDualStepInv_extFastDualStep :
    extFastDualStepInv m n (extFastDualStep m n p) = p := by
  rw [extFastDualStepInv_def, extFastDualStep_def,
    iterate_cancel (fun x ↦ extTriStepOneInv_extTriStepOne x), extTriStepZeroInv_extTriStepZero]

/-- Right-inverse identity $\tilde{G}_n^* \circ (\tilde{G}_n^*)^{-1} = \mathrm{id}$. -/
@[simp] theorem extFastDualStep_extFastDualStepInv :
    extFastDualStep m n (extFastDualStepInv m n p) = p := by
  rw [extFastDualStep_def, extFastDualStepInv_def, extTriStepZero_extTriStepZeroInv,
    iterate_cancel (fun x ↦ extTriStepOne_extTriStepOneInv x)]

/-- Young intertwining: $\mathcal{Y}(\tilde{G}_n(p)) = (\tilde{G}_n^*)^{-1}(\mathcal{Y}(p))$. -/
theorem youngConj_extFastStep :
    youngConj m (extFastStep m n p) = extFastDualStepInv m n (youngConj m p) := by
  rw [extFastStep_def, youngConj_extTriStepZero,
    iterate_comm (fun x ↦ youngConj_extTriStepOne x), extFastDualStepInv_def]

/-- Young intertwining: $\mathcal{Y}(\tilde{G}_n^*(p)) = \tilde{G}_n^{-1}(\mathcal{Y}(p))$. -/
theorem youngConj_extFastDualStep :
    youngConj m (extFastDualStep m n p) = extFastStepInv m n (youngConj m p) := by
  rw [extFastDualStep_def, iterate_comm (fun x ↦ youngConj_extTriStepOne x),
    youngConj_extTriStepZero, extFastStepInv_def]

/-- Conjugacy identity $\tilde{G}_n^* \circ \mathcal{Y} \circ \tilde{G}_n = \mathcal{Y}$. -/
theorem extFastDualStep_youngConj_extFastStep :
    extFastDualStep m n (youngConj m (extFastStep m n p)) = youngConj m p := by
  rw [youngConj_extFastStep, extFastDualStep_extFastDualStepInv]

/-- Dual conjugacy identity $\tilde{G}_n \circ \mathcal{Y} \circ \tilde{G}_n^* = \mathcal{Y}$. -/
theorem extFastStep_youngConj_extFastDualStep :
    extFastStep m n (youngConj m (extFastDualStep m n p)) = youngConj m p := by
  rw [youngConj_extFastDualStep, extFastStep_extFastStepInv]

end Explicit

section Coords
variable {m : ℕ} [NeZero m] (n : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
lemma extFastStep_snd_zero_of_two_le (hm : 2 ≤ m) :
    (extFastStep m n p).2 0 = p.2 0 + p.2 (idx1 m) := by
  have h1l : idx1 m ≠ Fin.last m := Fin.ne_of_val_ne (by simp; omega)
  rw [← Fin.castSucc_zero', extFastStep_snd_castSucc]; simp [h1l]
lemma extFastStep_snd_prev_of_two_le (hm : 2 ≤ m) :
    (extFastStep m n p).2 (affineIdxLast m).castSucc = (n : ℝ) * p.2 0 + p.2 (Fin.last m) := by
  have hne : affineIdxLast m ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
  rw [extFastStep_snd_castSucc]; simp [hne]
lemma extFastStep_one_snd_zero (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (extFastStep 1 n p).2 0 = ((n : ℝ) + 1) * p.2 0 + p.2 (Fin.last 1) := by
  rw [← Fin.castSucc_zero', extFastStep_snd_castSucc, idx1_one]
  simp only [ite_true, Fin.castSucc_zero']; ring
lemma extFastStepInv_snd_last_of_two_le (hm : 2 ≤ m) :
    (extFastStepInv m n p).2 (Fin.last m) =
      p.2 (affineIdxLast m).castSucc - (n : ℝ) * p.2 (Fin.last m) := by
  have hne : affineIdxLast m ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
  rw [extFastStepInv_def, extTriStepOneInv_iterate]; simp [← Fin.succ_affineIdxLast, hne]
lemma extFastStepInv_one_snd_last (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (extFastStepInv 1 n p).2 (Fin.last 1) = p.2 0 - ((n : ℝ) + 1) * p.2 (Fin.last 1) := by
  rw [extFastStepInv_def, extTriStepOneInv_iterate]
  simp only [ite_true, ← Fin.succ_affineIdxLast, extTriStepZeroInv_snd_succ, affineIdxLast_one,
    extTriStepZeroInv_snd_zero]; ring
end Coords
end ExtendedFastSteps

section DomainsAndDuality

section Defs
variable (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ)

/-- The domain $\mathrm{Domain}(\tilde{G}_n) = \{p \in \tilde{\nabla}_0(N) : p.1 \in
\mathrm{Domain}(G_n)\}$. -/
def extFastDom : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ extNablaZero m N | p.1 ∈ fastTriDomain m n}
lemma extFastDom_def :
    extFastDom m N n = {p ∈ extNablaZero m N | p.1 ∈ fastTriDomain m n} := by rfl

/-- The image $\mathrm{Image}(\tilde{G}_n) \subset \mathcal{P}_m(N)$. -/
def extFastImg : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  if 2 ≤ m then {p ∈ extNablaZero m N |
    0 < p.2 (affineIdxLast m).castSucc - (n : ℝ) * p.2 (Fin.last m) ∧
    p.2 (affineIdxLast m).castSucc - ((n : ℝ) + 1) * p.2 (Fin.last m) < 0}
  else {p ∈ partSpace m N | 0 < p.2 0 - ((n : ℝ) + 1) * p.2 (Fin.last m) ∧
    p.2 0 - ((n : ℝ) + 2) * p.2 (Fin.last m) < 0}
lemma extFastImg_def :
    extFastImg m N n = if 2 ≤ m then {p ∈ extNablaZero m N |
      0 < p.2 (affineIdxLast m).castSucc - (n : ℝ) * p.2 (Fin.last m) ∧
      p.2 (affineIdxLast m).castSucc - ((n : ℝ) + 1) * p.2 (Fin.last m) < 0}
    else {p ∈ partSpace m N | 0 < p.2 0 - ((n : ℝ) + 1) * p.2 (Fin.last m) ∧
      p.2 0 - ((n : ℝ) + 2) * p.2 (Fin.last m) < 0} := by rfl

/-- The dual domain $\mathrm{Domain}(\tilde{G}_n^*) \subset \tilde{\triangle}_0(N)$. -/
def extFastDualDom : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  if h : 2 ≤ m then {p ∈ extTriZero m N |
    p.1 ⟨2, Nat.lt_succ_of_le h⟩ < ((n : ℝ) + 1) * p.1 (idx1 m) - (n : ℝ) * p.1 0 ∧
    ((n : ℝ) + 2) * p.1 (idx1 m) - ((n : ℝ) + 1) * p.1 0 < p.1 ⟨2, Nat.lt_succ_of_le h⟩}
  else {p ∈ extTriZero m N | ((n : ℝ) + 1) * p.1 0 < ((n : ℝ) + 2) * p.1 (Fin.last m) ∧
    ((n : ℝ) + 3) * p.1 (Fin.last m) < ((n : ℝ) + 2) * p.1 0}
lemma extFastDualDom_def :
    extFastDualDom m N n = if h : 2 ≤ m then {p ∈ extTriZero m N |
      p.1 ⟨2, Nat.lt_succ_of_le h⟩ < ((n : ℝ) + 1) * p.1 (idx1 m) - (n : ℝ) * p.1 0 ∧
      ((n : ℝ) + 2) * p.1 (idx1 m) - ((n : ℝ) + 1) * p.1 0 < p.1 ⟨2, Nat.lt_succ_of_le h⟩}
    else {p ∈ extTriZero m N | ((n : ℝ) + 1) * p.1 0 < ((n : ℝ) + 2) * p.1 (Fin.last m) ∧
      ((n : ℝ) + 3) * p.1 (Fin.last m) < ((n : ℝ) + 2) * p.1 0} := by rfl

/-- The dual image $\mathrm{Image}(\tilde{G}_n^*) = \{p \in \tilde{\triangle}_0(N) :
n k_0 < k_m < (n + 1) k_0\}$. -/
def extFastDualImg : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ extTriZero m N |
    (n : ℝ) * p.2 0 < p.2 (Fin.last m) ∧ p.2 (Fin.last m) < ((n : ℝ) + 1) * p.2 0}
lemma extFastDualImg_def :
    extFastDualImg m N n = {p ∈ extTriZero m N |
      (n : ℝ) * p.2 0 < p.2 (Fin.last m) ∧ p.2 (Fin.last m) < ((n : ℝ) + 1) * p.2 0} := by rfl

/-- Every image $\mathrm{Image}(\tilde{G}_n)$ lies inside $\tilde{\nabla}_0(N)$. -/
theorem extFastImg_subset_extNablaZero : extFastImg m N n ⊆ extNablaZero m N := by
  intro p hp; by_cases hm : 2 ≤ m
  · simp only [extFastImg_def, hm, ite_true, Set.mem_ofPred_eq] at hp; exact hp.1
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; simp only [extFastImg_def, show ¬ (2 ≤ 1) by omega, ite_false,
      Set.mem_ofPred_eq] at hp
    have := mul_nonneg (Nat.cast_nonneg n) (hp.1.2.1 (Fin.last 1)).le
    exact ⟨hp.1, by linarith [hp.1.2.1 (Fin.last 1), hp.2.1]⟩
end Defs

section Membership
variable {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ} {p q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}

@[simp, grind =] lemma mem_extFastDom_iff :
    p ∈ extFastDom m N n ↔ p ∈ extNablaZero m N ∧ p.1 ∈ fastTriDomain m n := by rfl
/-- Exact characterization of `extFastDom 1 N n` in dimension $m = 1$. -/
theorem mem_extFastDom_one_iff {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ extFastDom 1 N n ↔ p ∈ partSpace 1 N ∧ p.2 (Fin.last 1) < p.2 0 ∧
      0 < p.1 0 - ((n : ℝ) + 1) * p.1 (Fin.last 1) ∧
      p.1 0 - ((n : ℝ) + 2) * p.1 (Fin.last 1) < 0 := by
  rw [mem_extFastDom_iff, mem_extNablaZero_iff, mem_fastTriDomain_one_iff]
  exact ⟨fun ⟨⟨hp, hk⟩, _, h1, h2⟩ ↦ ⟨hp, hk, h1, h2⟩,
    fun ⟨hp, hk, h1, h2⟩ ↦ ⟨⟨hp, hk⟩, hp.1, h1, h2⟩⟩
lemma mem_extFastImg_of_two_le (hm : 2 ≤ m) :
    p ∈ extFastImg m N n ↔ p ∈ extNablaZero m N ∧
      0 < p.2 (affineIdxLast m).castSucc - (n : ℝ) * p.2 (Fin.last m) ∧
      p.2 (affineIdxLast m).castSucc - ((n : ℝ) + 1) * p.2 (Fin.last m) < 0 := by
  simp [extFastImg_def, hm]
lemma mem_extFastImg_one_iff {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ extFastImg 1 N n ↔ p ∈ partSpace 1 N ∧ 0 < p.2 0 - ((n : ℝ) + 1) * p.2 (Fin.last 1) ∧
      p.2 0 - ((n : ℝ) + 2) * p.2 (Fin.last 1) < 0 := by simp [extFastImg_def]
lemma mem_extFastDualDom_of_two_le (hm : 2 ≤ m) :
    p ∈ extFastDualDom m N n ↔ p ∈ extTriZero m N ∧
      p.1 ⟨2, Nat.lt_succ_of_le hm⟩ < ((n : ℝ) + 1) * p.1 (idx1 m) - (n : ℝ) * p.1 0 ∧
      ((n : ℝ) + 2) * p.1 (idx1 m) - ((n : ℝ) + 1) * p.1 0 < p.1 ⟨2, Nat.lt_succ_of_le hm⟩ := by
  simp [extFastDualDom_def, hm]
lemma mem_extFastDualDom_one_iff {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ extFastDualDom 1 N n ↔ p ∈ partSpace 1 N ∧ p.1 0 < 2 * p.1 (Fin.last 1) ∧
      ((n : ℝ) + 1) * p.1 0 < ((n : ℝ) + 2) * p.1 (Fin.last 1) ∧
      ((n : ℝ) + 3) * p.1 (Fin.last 1) < ((n : ℝ) + 2) * p.1 0 := by
  simp only [extFastDualDom_def, show ¬ (2 ≤ 1) by omega, dite_false, Set.mem_ofPred_eq,
    mem_extTriZero_iff, mem_triConeZero_iff, idx1_one]
  exact ⟨fun ⟨⟨hp, _, h0⟩, h1, h2⟩ ↦ ⟨hp, by linarith, h1, h2⟩,
    fun ⟨hp, h0, h1, h2⟩ ↦ ⟨⟨hp, hp.1, by linarith⟩, h1, h2⟩⟩
@[simp, grind =] lemma mem_extFastDualImg_iff :
    p ∈ extFastDualImg m N n ↔ p ∈ extTriZero m N ∧
      (n : ℝ) * p.2 0 < p.2 (Fin.last m) ∧ p.2 (Fin.last m) < ((n : ℝ) + 1) * p.2 0 := by rfl

private lemma youngConj_fst_diff {m : ℕ} (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (i : Fin m) :
    (youngConj m p).1 i.castSucc - (youngConj m p).1 i.succ = p.2 ⟨m - i.val, by omega⟩ := by
  simp only [youngConj_fst_apply, Fin.val_castSucc, Fin.val_succ, ← Finset.sum_sub_distrib]
  let t : Fin (m + 1) := ⟨m - i.val, by omega⟩
  have hpt : ∀ j : Fin (m + 1), (if j.val ≤ m - i.val then p.2 j else 0) -
      (if j.val ≤ m - (i.val + 1) then p.2 j else 0) = if j = t then p.2 j else 0 := fun j ↦ by
    by_cases hj : j = t
    · subst hj; simp [t, show ¬ (m - i.val) ≤ m - (i.val + 1) by omega]
    · have hv : j.val ≠ m - i.val := fun heq ↦ hj (Fin.ext (by simp [t, heq]))
      by_cases hle : j.val ≤ m - (i.val + 1) <;>
        simp [hj, hle, show j.val ≤ m - i.val ↔ j.val ≤ m - (i.val + 1) by omega]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

/-- Dual membership: $\mathcal{Y}(p) \in \mathrm{Image}(\tilde{G}_n^*) \iff
p \in \mathrm{Domain}(\tilde{G}_n)$. -/
theorem youngConj_mem_extFastDualImg_iff :
    youngConj m p ∈ extFastDualImg m N n ↔ p ∈ extFastDom m N n := by
  simp only [mem_extFastDualImg_iff, mem_extFastDom_iff, mem_fastTriDomain_iff,
    youngConj_mem_extTriZero_iff, youngConj_snd_zero, youngConj_snd_last]
  exact and_congr_right fun hp ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨hp.1.1, by linarith, by linarith⟩,
     fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Dual membership: $\mathcal{Y}(p) \in \mathrm{Domain}(\tilde{G}_n^*) \iff
p \in \mathrm{Image}(\tilde{G}_n)$. -/
theorem youngConj_mem_extFastDualDom_iff :
    youngConj m p ∈ extFastDualDom m N n ↔ p ∈ extFastImg m N n := by
  by_cases hm : 2 ≤ m
  · rw [mem_extFastDualDom_of_two_le hm, mem_extFastImg_of_two_le hm, youngConj_mem_extTriZero_iff]
    have h01 : (youngConj m p).1 0 - (youngConj m p).1 (idx1 m) = p.2 (Fin.last m) := by
      have h := youngConj_fst_diff p (0 : Fin m)
      rw [Fin.castSucc_zero', ← idx1_eq_succ_zero] at h
      exact h.trans (congrArg p.2 (Fin.ext (by simp)))
    have h12 : (youngConj m p).1 (idx1 m) - (youngConj m p).1 ⟨2, Nat.lt_succ_of_le hm⟩ =
        p.2 (affineIdxLast m).castSucc := by
      have h := youngConj_fst_diff p ⟨1, by omega⟩
      have hc : (⟨1, by omega⟩ : Fin m).castSucc = idx1 m := Fin.ext rfl
      have hs : (⟨1, by omega⟩ : Fin m).succ = ⟨2, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
      have ht : (⟨m - 1, by omega⟩ : Fin (m + 1)) = (affineIdxLast m).castSucc := Fin.ext rfl
      rwa [hc, hs, ht] at h
    rw [← h01, ← h12]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; have hfin1 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [mem_extFastDualDom_one_iff, mem_extFastImg_one_iff, youngConj_mem_partSpace_iff,
      youngConj_fst_zero, youngConj_fst_last, Fin.sum_univ_two, hfin1]
    exact and_congr_right fun hp ↦ by
      have hn := mul_nonneg (Nat.cast_nonneg n) (hp.2.1 (Fin.last 1)).le
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩

/-- `extFastStep m n` maps `extFastDom m N n` into `extFastImg m N n`. -/
theorem extFastStep_mem_extFastImg (hp : p ∈ extFastDom m N n) :
    extFastStep m n p ∈ extFastImg m N n := by
  have h1 : (extTriStepOne m)^[n] p ∈ extTriZero m N := by
    have hcone : ((extTriStepOne m)^[n] p).1 ∈ triConeZero m := by
      rw [extTriStepOne_iterate]; exact iterate_triStepOne_mem_triConeZero hp.2
    refine ⟨⟨hcone.1, fun i ↦ ?_,
      (iterate_preserves (φ := fun x : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        ∑ i, x.1 i * x.2 i) (fun x ↦ sum_mul_extTriStepOne x) n p).trans hp.1.1.2.2⟩, hcone⟩
    rw [extTriStepOne_iterate]; dsimp only; split_ifs
    · have := mul_nonneg (Nat.cast_nonneg n) (hp.1.1.2.1 0).le; linarith [hp.1.1.2.1 (Fin.last m)]
    · exact hp.1.1.2.1 i
  have hnabla : extFastStep m n p ∈ extNablaZero m N := extTriStepZero_mem_extNablaZero h1
  by_cases hm : 2 ≤ m
  · rw [mem_extFastImg_of_two_le hm]
    refine ⟨hnabla, ?_, ?_⟩ <;> rw [extFastStep_snd_prev_of_two_le _ _ hm, extFastStep_snd_last]
    · linarith [hp.1.1.2.1 (Fin.last m)]
    · linarith [hp.1.2]
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; rw [mem_extFastImg_one_iff]
    refine ⟨hnabla.1, ?_, ?_⟩ <;> rw [extFastStep_one_snd_zero, extFastStep_snd_last]
    · linarith [hp.1.1.2.1 (Fin.last 1)]
    · linarith [hp.1.2]

/-- `extFastStepInv m n` maps `extFastImg m N n` into `extFastDom m N n`. -/
theorem extFastStepInv_mem_extFastDom (hq : q ∈ extFastImg m N n) :
    extFastStepInv m n q ∈ extFastDom m N n := by
  have hqN : q ∈ extNablaZero m N := extFastImg_subset_extNablaZero m N n hq
  have hr : extTriStepZeroInv m q ∈ extTriZero m N := extTriStepZeroInv_mem_extTriZero hqN
  have hcone : (extFastStepInv m n q).1 ∈ triCone m := by
    rw [mem_triCone_iff_succ]
    refine ⟨fun i ↦ ?_, by rw [← Fin.succ_affineIdxLast, extFastStepInv_fst_succ]
                           exact triCone_pos hqN.1.1 _⟩
    rw [extFastStepInv_fst_succ]; by_cases hi : i = 0
    · subst hi; rw [Fin.castSucc_zero', extFastStepInv_fst_zero]
      have := mul_nonneg (Nat.cast_nonneg n) (triCone_pos hqN.1.1 (affineIdxLast m).castSucc).le
      linarith [hqN.1.1.2]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
      let k : Fin m := ⟨i.val - 1, by omega⟩
      have hcast : i.castSucc = k.succ := Fin.ext (by simp [k]; omega)
      rw [hcast, extFastStepInv_fst_succ]; exact hqN.1.1.1 (Fin.lt_def.mpr (by dsimp [k]; omega))
  have hlast : 0 < (extFastStepInv m n q).2 (Fin.last m) ∧
      (extFastStepInv m n q).2 (Fin.last m) < (extFastStepInv m n q).2 0 := by
    rw [extFastStepInv_snd_zero]; by_cases hm : 2 ≤ m
    · rcases (mem_extFastImg_of_two_le hm).mp hq with ⟨_, h1, h2⟩
      rw [extFastStepInv_snd_last_of_two_le _ _ hm]; exact ⟨h1, by linarith⟩
    · have hm1 : m = 1 := by have := NeZero.pos m; omega
      subst hm1; rcases mem_extFastImg_one_iff.mp hq with ⟨_, h1, h2⟩
      rw [extFastStepInv_one_snd_last]; exact ⟨h1, by linarith⟩
  have hpos2 : ∀ i, 0 < (extFastStepInv m n q).2 i := fun i ↦ by
    by_cases hi : i = Fin.last m
    · exact hi ▸ hlast.1
    · rw [extFastStepInv_def, extTriStepOneInv_iterate]; simpa [hi] using hr.1.2.1 i
  have h1 : (extFastStepInv m n q).1 (idx1 m) = q.1 0 := by
    rw [idx1_eq_succ_zero, extFastStepInv_fst_succ, Fin.castSucc_zero']
  have hl : (extFastStepInv m n q).1 (Fin.last m) = q.1 (affineIdxLast m).castSucc := by
    rw [← Fin.succ_affineIdxLast, extFastStepInv_fst_succ]
  have hsum : ∑ i, (extFastStepInv m n q).1 i * (extFastStepInv m n q).2 i = N := by
    rw [extFastStepInv_def,
      iterate_preserves (φ := fun x : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        ∑ i, x.1 i * x.2 i) (fun x ↦ sum_mul_extTriStepOneInv x) n,
      sum_mul_extTriStepZeroInv, hqN.1.2.2]
  refine ⟨⟨⟨hcone, hpos2, hsum⟩, hlast.2⟩, hcone, ?_, ?_⟩
  · rw [extFastStepInv_fst_zero, h1, hl]; linarith [hqN.1.1.2]
  · rw [extFastStepInv_fst_zero, h1, hl]
    linarith [hqN.1.1.1 (Fin.castSucc_lt_last (affineIdxLast m))]

end Membership

section Bijections
variable (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ)

/-- Young conjugation bijects `extFastDom m N n` onto `extFastDualImg m N n`. -/
theorem bijOn_youngConj_extFastDom_extFastDualImg :
    Set.BijOn (youngConj m) (extFastDom m N n) (extFastDualImg m N n) :=
  bijOn_of_inv (fun _ hp ↦ youngConj_mem_extFastDualImg_iff.mpr hp)
    (fun _ hq ↦ youngConj_mem_extFastDualImg_iff.mp (by simpa using hq))
    (youngConj_youngConj m) (youngConj_youngConj m)

/-- Young conjugation bijects `extFastImg m N n` onto `extFastDualDom m N n`. -/
theorem bijOn_youngConj_extFastImg_extFastDualDom :
    Set.BijOn (youngConj m) (extFastImg m N n) (extFastDualDom m N n) :=
  bijOn_of_inv (fun _ hp ↦ youngConj_mem_extFastDualDom_iff.mpr hp)
    (fun _ hq ↦ youngConj_mem_extFastDualDom_iff.mp (by simpa using hq))
    (youngConj_youngConj m) (youngConj_youngConj m)

/-- Bijection $\tilde{G}_n : \mathrm{Domain}(\tilde{G}_n) \to \mathrm{Image}(\tilde{G}_n)$. -/
theorem bijOn_extFastStep : Set.BijOn (extFastStep m n) (extFastDom m N n) (extFastImg m N n) :=
  bijOn_of_inv (fun _ ↦ extFastStep_mem_extFastImg) (fun _ ↦ extFastStepInv_mem_extFastDom)
    (extFastStepInv_extFastStep m n) (extFastStep_extFastStepInv m n)

/-- Bijection $\tilde{G}_n^* : \mathrm{Domain}(\tilde{G}_n^*) \to \mathrm{Image}(\tilde{G}_n^*)$. -/
theorem bijOn_extFastDualStep :
    Set.BijOn (extFastDualStep m n) (extFastDualDom m N n) (extFastDualImg m N n) :=
  bijOn_of_inv
    (fun p hp ↦ by
      have heq : extFastDualStep m n p = youngConj m (extFastStepInv m n (youngConj m p)) := by
        rw [← youngConj_extFastDualStep, youngConj_youngConj]
      rw [heq, youngConj_mem_extFastDualImg_iff]
      exact extFastStepInv_mem_extFastDom (youngConj_mem_extFastDualDom_iff.mp (by simpa using hp)))
    (fun q hq ↦ by
      have heq : extFastDualStepInv m n q = youngConj m (extFastStep m n (youngConj m q)) := by
        rw [youngConj_extFastStep, youngConj_youngConj]
      rw [heq, youngConj_mem_extFastDualDom_iff]
      exact extFastStep_mem_extFastImg (youngConj_mem_extFastDualImg_iff.mp (by simpa using hq)))
    (extFastDualStepInv_extFastDualStep m n) (extFastDualStep_extFastDualStepInv m n)

/-- The extended fast domains $\mathrm{Domain}(\tilde{G}_n)$ are pairwise disjoint across $n$. -/
theorem pairwise_disjoint_extFastDom :
    Pairwise fun n₁ n₂ ↦ Disjoint (extFastDom m N n₁) (extFastDom m N n₂) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    Set.disjoint_left.mp (pairwise_disjoint_fastTriDomain m hne) h1.2 h2.2

/-- The extended fast images $\mathrm{Image}(\tilde{G}_n)$ are pairwise disjoint across $n$. -/
theorem pairwise_disjoint_extFastImg :
    Pairwise fun n₁ n₂ ↦ Disjoint (extFastImg m N n₁) (extFastImg m N n₂) := fun n₁ n₂ hne ↦
  Set.disjoint_left.mpr fun p h1 h2 ↦ by
    by_cases hm : 2 ≤ m
    · rcases (mem_extFastImg_of_two_le hm).mp h1 with ⟨hp, ha1, ha2⟩
      rcases (mem_extFastImg_of_two_le hm).mp h2 with ⟨_, hb1, hb2⟩
      exact disjoint_of_interval_bounds (p.2 (affineIdxLast m).castSucc)
        (hp.1.2.1 (Fin.last m)) hne (by linarith) (by linarith) (by linarith) (by linarith)
    · have hm1 : m = 1 := by have := NeZero.pos m; omega
      subst hm1; rcases mem_extFastImg_one_iff.mp h1 with ⟨hp, ha1, ha2⟩
      rcases mem_extFastImg_one_iff.mp h2 with ⟨_, hb1, hb2⟩
      exact disjoint_of_interval_bounds (p.2 0) (hp.2.1 (Fin.last 1)) (by omega : n₁ + 1 ≠ n₂ + 1)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)

end Bijections
end DomainsAndDuality

section GlobalFastMap

section Defs
variable (m : ℕ) [NeZero m] (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))

/-- The forward Gauss branch index on $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
noncomputable def extFastIndex : ℕ := fastTriIndex m p.1
lemma extFastIndex_def : extFastIndex m p = fastTriIndex m p.1 := by rfl

/-- The global Gauss natural extension $\tilde{G}$ on $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
noncomputable def extFastMap : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  extFastStep m (extFastIndex m p) p
lemma extFastMap_def : extFastMap m p = extFastStep m (extFastIndex m p) p := by rfl

/-- Semiconjugacy: first-coordinate projection intertwines $\tilde{G}$ with $G$. -/
@[simp, grind =] theorem fst_extFastMap : (extFastMap m p).1 = fastTriMap m p.1 := by
  rw [extFastMap_def, extFastStep_fst, extFastIndex_def, fastTriMap_def]

/-- The inverse Gauss branch index on $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$. -/
noncomputable def extFastInvIndex : ℕ :=
  if 2 ≤ m then ⌊p.2 (affineIdxLast m).castSucc / p.2 (Fin.last m)⌋₊
  else ⌊p.2 0 / p.2 (Fin.last m)⌋₊ - 1
lemma extFastInvIndex_def :
    extFastInvIndex m p = if 2 ≤ m then ⌊p.2 (affineIdxLast m).castSucc / p.2 (Fin.last m)⌋₊
      else ⌊p.2 0 / p.2 (Fin.last m)⌋₊ - 1 := by rfl

/-- The global inverse Gauss natural extension $\tilde{G}^{-1}$. -/
noncomputable def extFastMapInv : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  extFastStepInv m (extFastInvIndex m p) p
lemma extFastMapInv_def : extFastMapInv m p = extFastStepInv m (extFastInvIndex m p) p := by rfl
end Defs

section Properties
variable {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ} {p q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}

/-- On $\mathrm{Domain}(\tilde{G}_n)$, the forward index equals $n$. -/
theorem extFastIndex_eq_of_mem (hp : p ∈ extFastDom m N n) : extFastIndex m p = n :=
  fastTriIndex_eq_of_mem hp.2

/-- On $\mathrm{Domain}(\tilde{G}_n)$, $\tilde{G}$ agrees with $\tilde{G}_n$. -/
theorem extFastMap_eq_extFastStep_of_mem (hp : p ∈ extFastDom m N n) :
    extFastMap m p = extFastStep m n p := by rw [extFastMap_def, extFastIndex_eq_of_mem hp]

/-- On $\mathrm{Domain}(\tilde{G}_n)$, $\tilde{G}$ equals $(\tilde{T})^{n + 1}$. -/
theorem extFastMap_eq_iterate_extTriMap_of_mem (hp : p ∈ extFastDom m N n) :
    extFastMap m p = (extTriMap m)^[n + 1] p := by
  have hiter : ∀ r ≤ n, (extTriMap m)^[r] p = (extTriStepOne m)^[r] p := fun r hr ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hr)]
        have h1 := iterate_triStepOne_mem_triConeOne hp.2 hr
        exact extTriMap_eq_extTriStepOne (by rw [extTriStepOne_iterate]; exact h1.2.le)
  rw [extFastMap_eq_extFastStep_of_mem hp, Function.iterate_succ_apply', hiter n le_rfl,
    extFastStep_def]
  have h0 := iterate_triStepOne_mem_triConeZero hp.2
  exact (extTriMap_eq_extTriStepZero (by rw [extTriStepOne_iterate]; exact h0.2)).symm

/-- On $\mathrm{Image}(\tilde{G}_n)$, the inverse index equals $n$. -/
theorem extFastInvIndex_eq_of_mem (hp : p ∈ extFastImg m N n) : extFastInvIndex m p = n := by
  rw [extFastInvIndex_def]; by_cases hm : 2 ≤ m
  · simp only [hm, ite_true]
    rcases (mem_extFastImg_of_two_le hm).mp hp with ⟨hpN, h1, h2⟩
    exact floor_eq_of_bounds (hpN.1.2.1 (Fin.last m)) (by linarith) (by linarith)
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1; simp only [show ¬ (2 ≤ 1) by omega, ite_false]
    rcases mem_extFastImg_one_iff.mp hp with ⟨hp', h1, h2⟩
    have hfl : ⌊p.2 0 / p.2 (Fin.last 1)⌋₊ = n + 1 :=
      floor_eq_of_bounds (hp'.2.1 (Fin.last 1))
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
        (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    rw [hfl, Nat.add_sub_cancel]

/-- On $\mathrm{Image}(\tilde{G}_n)$, $\tilde{G}^{-1}$ agrees with $\tilde{G}_n^{-1}$. -/
theorem extFastMapInv_eq_extFastStepInv_of_mem (hp : p ∈ extFastImg m N n) :
    extFastMapInv m p = extFastStepInv m n p := by
  rw [extFastMapInv_def, extFastInvIndex_eq_of_mem hp]

/-- Left-inverse identity $\tilde{G}^{-1}(\tilde{G}(p)) = p$ on $\bigcup_n \mathrm{Domain}_n$. -/
theorem extFastMapInv_extFastMap (hp : p ∈ ⋃ n, extFastDom m N n) :
    extFastMapInv m (extFastMap m p) = p := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
  rw [extFastMap_eq_extFastStep_of_mem hn,
    extFastMapInv_eq_extFastStepInv_of_mem (extFastStep_mem_extFastImg hn),
    extFastStepInv_extFastStep]

/-- Right-inverse identity $\tilde{G}(\tilde{G}^{-1}(q)) = q$ on $\bigcup_n \mathrm{Image}_n$. -/
theorem extFastMap_extFastMapInv (hq : q ∈ ⋃ n, extFastImg m N n) :
    extFastMap m (extFastMapInv m q) = q := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  rw [extFastMapInv_eq_extFastStepInv_of_mem hn,
    extFastMap_eq_extFastStep_of_mem (extFastStepInv_mem_extFastDom hn),
    extFastStep_extFastStepInv]
end Properties

section GlobalResults
variable (m : ℕ) [NeZero m]

/-- Global bijection $\tilde{G} : \bigcup_n \mathrm{Domain}_n \to \bigcup_n \mathrm{Image}_n$. -/
theorem bijOn_extFastMap (N : ℝ) :
    Set.BijOn (extFastMap m) (⋃ n, extFastDom m N n) (⋃ n, extFastImg m N n) :=
  ⟨fun _ hp ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hp
     Set.mem_iUnion.mpr ⟨n, extFastMap_eq_extFastStep_of_mem hn ▸ extFastStep_mem_extFastImg hn⟩,
   fun _ hx _ hy h ↦ by
     simpa [extFastMapInv_extFastMap hx, extFastMapInv_extFastMap hy] using
       congrArg (extFastMapInv m) h,
   fun _ hq ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hq
     ⟨extFastMapInv m _, Set.mem_iUnion.mpr
       ⟨n, extFastMapInv_eq_extFastStepInv_of_mem hn ▸ extFastStepInv_mem_extFastDom hn⟩,
       extFastMap_extFastMapInv hq⟩⟩

/-- Non-vacuity: `extFastDom m N n` is nonempty for $m \ge 1$, $N > 0$, $n \in \mathbb{N}$. -/
theorem nonempty_extFastDom {N : ℝ} (hN : 0 < N) (n : ℕ) : (extFastDom m N n).Nonempty := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  let lam : Fin (m + 1) → ℝ := fun i ↦
    if i = 0 then (m : ℝ) + (n : ℝ) + (1 / 2 : ℝ) else (m + 1 : ℝ) - i.val
  have hlam_idx1 : lam (idx1 m) = (m : ℝ) := by
    simp only [lam, idx1_ne_zero m, ite_false, val_idx1, Nat.cast_one]; ring
  have hlam_last : lam (Fin.last m) = 1 := by
    simp only [lam, last_ne_zero m, ite_false, Fin.val_last]; ring
  have hcone : lam ∈ triCone m := by
    rw [mem_triCone_iff_succ]
    refine ⟨fun i ↦ ?_, by rw [hlam_last]; norm_num⟩
    have hs : lam i.succ = (m + 1 : ℝ) - ((i.val : ℝ) + 1) := by simp [lam, Fin.succ_ne_zero i]
    rw [hs]; by_cases hi : i = 0
    · subst hi; simp only [Fin.castSucc_zero', Fin.val_zero, lam, ite_true]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [lam, castSucc_ne_zero_of_ne hi, ite_false, Fin.val_castSucc]; linarith
  have hfast : lam ∈ fastTriDomain m n :=
    ⟨hcone, by simp only [lam, ite_true, hlam_idx1, hlam_last]; linarith,
      by simp only [lam, ite_true, hlam_idx1, hlam_last]; linarith⟩
  let k₀ : Fin (m + 1) → ℝ := fun i ↦ (m + 1 : ℝ) - i.val
  have hk₀ : ∀ i : Fin (m + 1), 0 < k₀ i := fun i ↦ by
    have : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [k₀]; linarith
  let D : ℝ := ∑ i : Fin (m + 1), lam i * k₀ i
  have hD : 0 < D := Finset.sum_pos
    (fun i _ ↦ mul_pos (triCone_pos hcone i) (hk₀ i)) Finset.univ_nonempty
  let c : ℝ := N / D
  have hc : 0 < c := div_pos hN hD
  refine ⟨(lam, fun i ↦ c * k₀ i), ⟨⟨hcone, fun i ↦ mul_pos hc (hk₀ i), ?_⟩, ?_⟩, hfast⟩
  · have hmul : ∀ i : Fin (m + 1), lam i * (c * k₀ i) = c * (lam i * k₀ i) := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]; exact div_mul_cancel₀ N hD.ne'
  · refine mul_lt_mul_of_pos_left ?_ hc; dsimp [k₀]; simp only [Nat.cast_zero]; linarith

/-- Non-vacuity: `extFastImg m N n` is nonempty for $m \ge 1$, $N > 0$, $n \in \mathbb{N}$. -/
theorem nonempty_extFastImg {N : ℝ} (hN : 0 < N) (n : ℕ) : (extFastImg m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastDom m hN n; ⟨extFastStep m n p, extFastStep_mem_extFastImg hp⟩

/-- Non-vacuity: `extFastDualImg m N n` is nonempty for $m \ge 1$, $N > 0$, $n \in \mathbb{N}$. -/
theorem nonempty_extFastDualImg {N : ℝ} (hN : 0 < N) (n : ℕ) : (extFastDualImg m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastDom m hN n
  ⟨youngConj m p, youngConj_mem_extFastDualImg_iff.mpr hp⟩

/-- Non-vacuity: `extFastDualDom m N n` is nonempty for $m \ge 1$, $N > 0$, $n \in \mathbb{N}$. -/
theorem nonempty_extFastDualDom {N : ℝ} (hN : 0 < N) (n : ℕ) : (extFastDualDom m N n).Nonempty :=
  let ⟨p, hp⟩ := nonempty_extFastImg m hN n
  ⟨youngConj m p, youngConj_mem_extFastDualDom_iff.mpr hp⟩
end GlobalResults

/-- Counterexample showing the printed formula $\lambda_1 - n(\lambda_0 - \lambda_m)$ disagrees
with $\tilde{G}_n^* = \tilde{T}_1^n \circ \tilde{T}_0$ on `extFastDualDom 2 29 1`. -/
theorem extFastDualStep_sourceFormula_counterexample :
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![14, 10, 5], ![1, 1, 1])
    p ∈ extFastDualDom 2 29 1 ∧
      (extFastDualStep 2 1 p).1 0 ≠ p.1 (idx1 2) - (1 : ℝ) * (p.1 0 - p.1 (Fin.last 2)) := by
  intro p
  have hpart : p ∈ partSpace 2 29 := by
    rw [mem_partSpace_iff, mem_triCone_iff_succ]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [p], by norm_num [p]⟩,
      fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_three]; norm_num⟩
  have hdom : p ∈ extFastDualDom 2 29 1 := by
    rw [mem_extFastDualDom_of_two_le (le_refl 2)]
    refine ⟨⟨hpart, hpart.1, by norm_num [p, idx1_def]⟩, ?_, ?_⟩ <;> norm_num [p, idx1_def]
  exact ⟨hdom, by rw [extFastDualStep_fst_zero]; norm_num [p, idx1_def]⟩

/-- Counterexample showing the printed $m = 1$ upper bound $\lambda_0 - \lambda_1 - (n + 2)\lambda_1
< 0$ admits $p \in \tilde{\nabla}_0(12) \setminus \mathrm{Domain}(\tilde{G}_0)$ whose image leaves
$\mathcal{P}_1(12)$. -/
theorem extFastDom_one_sourceFormula_counterexample :
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![5, 2], ![2, 1])
    p ∈ extNablaZero 1 12 ∧ 0 < p.1 0 - ((0 : ℕ) + 1 : ℝ) * p.1 (Fin.last 1) ∧
      p.1 0 - p.1 (idx1 1) - ((0 : ℕ) + 2 : ℝ) * p.1 (Fin.last 1) < 0 ∧
      p ∉ extFastDom 1 12 0 ∧ extFastStep 1 0 p ∉ partSpace 1 12 := by
  intro p
  have hpart : p ∈ partSpace 1 12 := by
    rw [mem_partSpace_iff, mem_triCone_iff_succ]
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num [p], by norm_num [p]⟩,
      fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hnotdom : p ∉ extFastDom 1 12 0 := by
    rw [mem_extFastDom_one_iff]; rintro ⟨_, _, _, hlt⟩; norm_num [p] at hlt
  have hnotpart : extFastStep 1 0 p ∉ partSpace 1 12 := fun hp' ↦ by
    have hlt := hp'.1.1 (show (0 : Fin 2) < Fin.last 1 by decide)
    rw [extFastStep_fst, fastTriStep_zero, fastTriStep_last, idx1_one] at hlt; norm_num [p] at hlt
  exact ⟨⟨hpart, by norm_num [p]⟩, by norm_num [p], by norm_num [p, idx1_one], hnotdom, hnotpart⟩

end GlobalFastMap

attribute [nolint defsWithUnderscore]
  fastTriDomain fastTriIndex fastTriStep fastTriMap extFastDom extFastImg extFastDualDom
  extFastDualImg extFastStep extFastDualStep extFastStepInv extFastDualStepInv extFastIndex
  extFastInvIndex extFastMap extFastMapInv

end Papers.arxiv_2606_28014
