module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.OuterCode
public import Papers.arxiv_2609_37578.MultipermBase
import PaperLib.Order.Monotone.OrderPreservingCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Profiles and Block-Monotone Outer Realization

Formalizes the strictly $\lambda$-regular profile framework, block-monotone outer domain, and
Lemma `mp:lem:regular-outer-realization` from Section 5.6
(`\subsection{Regular Profiles and the PID-to-SID Transition}`, ) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`).

## Main declarations

- Strictly $\lambda$-regular profiles and block-monotone outer domain: `regProfile`,
  `profileLen_regProfile`, `RegMultiPerm`, `card_regMultiPerm_mul`, `strictRegCast`,
  `IsStrictRegSystematic`, `regCodeRedundancy`, `regCodeRedundancy_image_eq`,
  `regCodeRedundancyConst`, `regCodeRedundancy_image_sub_le`, `regOuterDomain_idx_lt`,
  `regOuterDomain`, `card_regOuterDomain`, `regOuterDomain_card_mul_ge`.
- Regular outer realization (`mp:lem:regular-outer-realization`): `regOuterBestSyndrome`,
  `regOuterCodeClass`, `regOuterCodeClass_disjoint`, `regOuterCodeClass_card_mul_ge`,
  `interleaveReg`, `interleaveReg_filterSeq`, `interleaveReg_isStrictRegSystematic`,
  `interleaveReg_stableLift`, `interleaveReg_thetaProj_pid_mem`,
  `interleaveReg_thetaProj_sid_mem`, `outerDictLookup_regPID_eq_some`,
  `outerDictLookup_regSID_eq_some` (`mp:eq:regular-lift-interleaving`,
  `mp:eq:regular-outer-projection`).

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:subsec:regular`, `mp:lem:regular-outer-realization`,
  `mp:eq:regular-lift-interleaving`, `mp:eq:regular-outer-projection`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Strictly $\lambda$-Regular Profiles and Block-Monotone Outer Domain (§5.6) -/

/-- Strictly $\lambda$-regular composition profile $(\lambda, \dots, \lambda) \in \mathbb{N}^k$. -/
def regProfile (k lam : ℕ) : Fin k → ℕ := fun _ ↦ lam

lemma regProfile_def (k lam : ℕ) : regProfile k lam = fun _ ↦ lam := by rfl

@[simp]
lemma regProfile_apply (k lam : ℕ) (a : Fin k) : regProfile k lam a = lam := by rfl

@[simp]
theorem profileLen_regProfile (k lam : ℕ) : profileLen (regProfile k lam) = k * lam := by
  change ∑ _ : Fin k, regProfile k lam _ = k * lam; simp [regProfile_apply]

/-- Strictly $\lambda$-regular multipermutation space $\mathcal{M}_{k,\lambda}$. -/
abbrev RegMultiPerm (k lam : ℕ) : Type := MultiPerm (regProfile k lam)

/-- **Regular Fixed-Composition Cardinality**:
$|\mathcal{M}_{k,\lambda}| \cdot (\lambda!)^k = (k\lambda)!$. -/
theorem card_regMultiPerm_mul (k lam : ℕ) :
    Fintype.card (RegMultiPerm k lam) * (lam.factorial) ^ k = (k * lam).factorial := by
  simpa [RegMultiPerm, regProfile_apply] using card_multiPerm (regProfile k lam)

/-- Cast a strictly regular multipermutation along an alphabet-size equality. -/
def strictRegCast {k₁ k₂ lam : ℕ} (h : k₁ = k₂) (x : RegMultiPerm k₁ lam) :
    RegMultiPerm k₂ lam :=
  ⟨fun i ↦ finCongr h (x.1 (finCongr (by rw [profileLen_regProfile, profileLen_regProfile, h]) i)),
   fun a ↦ by subst h; exact x.2 a⟩

@[simp]
lemma strictRegCast_rfl {k lam : ℕ} (x : RegMultiPerm k lam) : strictRegCast rfl x = x := by rfl

@[simp]
lemma strictRegCast_apply {k₁ k₂ lam : ℕ} (h : k₁ = k₂) (x : RegMultiPerm k₁ lam)
    (i : Fin (profileLen (regProfile k₂ lam))) :
    (strictRegCast h x).1 i =
      finCongr h
        (x.1 (finCongr (by rw [profileLen_regProfile, profileLen_regProfile, h]) i)) := by rfl

/-- A strictly $\lambda$-regular systematic encoder $\mathrm{Enc} : \mathcal{M}_{k,\lambda} \to
\mathcal{M}_{k+s,\lambda}$ is injective and satisfies $\mathrm{Enc}(x)|_{[k]} = x$. -/
def IsStrictRegSystematic {k s lam : ℕ}
    (enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam) : Prop :=
  Function.Injective enc ∧
    ∀ x : RegMultiPerm k lam,
      filterSeq (enc x).1 (fun a : Fin (k + s) ↦ a.val < k) =
        (List.ofFn x.1).map (Fin.castAdd s)

lemma isStrictRegSystematic_def {k s lam : ℕ}
    (enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam) :
    IsStrictRegSystematic enc = (Function.Injective enc ∧ ∀ x : RegMultiPerm k lam,
      filterSeq (enc x).1 (fun a : Fin (k + s) ↦ a.val < k) =
        (List.ofFn x.1).map (Fin.castAdd s)) := by rfl

@[simp]
lemma isStrictRegSystematic_iff {k s lam : ℕ}
    {enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam} :
    IsStrictRegSystematic enc ↔ Function.Injective enc ∧ ∀ x : RegMultiPerm k lam,
      filterSeq (enc x).1 (fun a : Fin (k + s) ↦ a.val < k) =
        (List.ofFn x.1).map (Fin.castAdd s) := by rfl

theorem isStrictRegSystematic_of_filterSeq {k s lam : ℕ}
    {enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam}
    (h : ∀ x : RegMultiPerm k lam,
      filterSeq (enc x).1 (fun a : Fin (k + s) ↦ a.val < k) =
        (List.ofFn x.1).map (Fin.castAdd s)) :
    IsStrictRegSystematic enc :=
  ⟨fun x₁ x₂ heq ↦ Subtype.ext <| List.ofFn_injective <|
    List.map_injective_iff.mpr (Fin.castAdd_injective k s)
      ((h x₁).symm.trans ((congrArg (fun c ↦ filterSeq c.1 _) heq).trans (h x₂))), h⟩

/-- Code redundancy $\mathrm{red}(\mathcal{C}) = \log_2(|\mathcal{M}_{k,\lambda}| / |\mathcal{C}|)$
on $\mathcal{M}_{k,\lambda}$. -/
noncomputable def regCodeRedundancy (k lam : ℕ) (C : Finset (RegMultiPerm k lam)) : ℝ :=
  Real.logb 2 ((Fintype.card (RegMultiPerm k lam) : ℝ) / (C.card : ℝ))

lemma regCodeRedundancy_def (k lam : ℕ) (C : Finset (RegMultiPerm k lam)) :
    regCodeRedundancy k lam C =
      Real.logb 2 ((Fintype.card (RegMultiPerm k lam) : ℝ) / (C.card : ℝ)) := by rfl

/-- Exact redundancy identity (`multipermutation.tex:417-420`): for any injective encoder
`enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam`,
$\mathrm{red}(\mathrm{im}\,\mathrm{Enc}) =
\log_2\frac{(k\lambda + s\lambda)!}{(k\lambda)!(\lambda!)^s}$. -/
theorem regCodeRedundancy_image_eq {k s lam : ℕ}
    {enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam} (hinj : Function.Injective enc) :
    regCodeRedundancy (k + s) lam (Finset.univ.image enc) =
      Real.logb 2 (((k * lam + s * lam).factorial : ℝ) /
        (((k * lam).factorial : ℝ) * ((lam.factorial : ℝ) ^ s))) := by
  rw [regCodeRedundancy_def, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have h1 : (Fintype.card (RegMultiPerm (k + s) lam) : ℝ) * ((lam.factorial : ℝ) ^ (k + s)) =
      ((k * lam + s * lam).factorial : ℝ) := by
    have hm := card_regMultiPerm_mul (k + s) lam; rw [Nat.add_mul] at hm; exact_mod_cast hm
  have h2 : (Fintype.card (RegMultiPerm k lam) : ℝ) * ((lam.factorial : ℝ) ^ k) =
      ((k * lam).factorial : ℝ) := by exact_mod_cast card_regMultiPerm_mul k lam
  have hlpos : (0 : ℝ) < (lam.factorial : ℝ) := by positivity
  have hcpos : (0 : ℝ) < (Fintype.card (RegMultiPerm k lam) : ℝ) := by
    have : 0 < Fintype.card (RegMultiPerm k lam) := by
      by_contra h0; have hm := card_regMultiPerm_mul k lam
      rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hm
      exact (Nat.factorial_pos (k * lam)).ne hm
    positivity
  congr 1; rw [div_eq_div_iff hcpos.ne' (by positivity)]
  calc (Fintype.card (RegMultiPerm (k + s) lam) : ℝ) *
        (((k * lam).factorial : ℝ) * (lam.factorial : ℝ) ^ s)
      = ((Fintype.card (RegMultiPerm (k + s) lam) : ℝ) * (lam.factorial : ℝ) ^ (k + s)) *
          (Fintype.card (RegMultiPerm k lam) : ℝ) := by rw [← h2, pow_add]; ring
    _ = ((k * lam + s * lam).factorial : ℝ) * (Fintype.card (RegMultiPerm k lam) : ℝ) := by rw [h1]

/-- Non-asymptotic $O_{s,\lambda}(1)$ redundancy constant for strictly regular encoders. -/
noncomputable def regCodeRedundancyConst (s lam : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (s * lam), Real.logb 2 ((j + 2 : ℕ) : ℝ)) +
    (s : ℝ) * Real.logb 2 (lam.factorial : ℝ)

lemma regCodeRedundancyConst_def (s lam : ℕ) :
    regCodeRedundancyConst s lam =
      (∑ j ∈ Finset.range (s * lam), Real.logb 2 ((j + 2 : ℕ) : ℝ)) +
        (s : ℝ) * Real.logb 2 (lam.factorial : ℝ) := by rfl

/-- Asymptotic redundancy expansion (`multipermutation.tex:417-420`): for $k \ge 1$ and
$\lambda \ge 1$,
$|\mathrm{red}(\mathrm{im}\,\mathrm{Enc}) - (s\lambda)\log_2(k\lambda)| \le O_{s,\lambda}(1)$. -/
theorem regCodeRedundancy_image_sub_le {k s lam : ℕ} (hk : 1 ≤ k) (hlam : 1 ≤ lam)
    {enc : RegMultiPerm k lam → RegMultiPerm (k + s) lam} (hinj : Function.Injective enc) :
    |regCodeRedundancy (k + s) lam (Finset.univ.image enc) -
        ((s * lam : ℕ) : ℝ) * Real.logb 2 ((k * lam : ℕ) : ℝ)| ≤
      regCodeRedundancyConst s lam := by
  rw [regCodeRedundancy_image_eq hinj, show Real.logb 2 (((k * lam + s * lam).factorial : ℝ) /
      (((k * lam).factorial : ℝ) * ((lam.factorial : ℝ) ^ s))) =
      encoderRedundancy (k * lam) (s * lam) - (s : ℝ) * Real.logb 2 (lam.factorial : ℝ) by
    rw [encoderRedundancy_def, div_mul_eq_div_div,
      Real.logb_div (by positivity) (by positivity), Real.logb_pow], regCodeRedundancyConst_def]
  obtain ⟨hlo, hhi⟩ := encoderRedundancy_bounds (n := k * lam) (r := s * lam) (Nat.mul_pos hk hlam)
  have hS : 0 ≤ ∑ j ∈ Finset.range (s * lam), Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun j _ ↦
      Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ j + 2 by omega))
  have hB : 0 ≤ (s : ℝ) * Real.logb 2 (lam.factorial : ℝ) :=
    mul_nonneg (Nat.cast_nonneg s)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.factorial_pos lam))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma regOuterDomain_idx_lt {s lam : ℕ} (b : Fin s) (i : Fin lam) :
    b.val * lam + i.val < s * lam := by
  nlinarith [Nat.mul_le_mul_right lam b.isLt, i.isLt]

private def blockPairEquiv (s lam : ℕ) : Fin s × Fin lam ≃ Fin (s * lam) where
  toFun p := ⟨p.1.val * lam + p.2.val, regOuterDomain_idx_lt p.1 p.2⟩
  invFun r :=
    have hlam : 0 < lam := by
      by_contra h0; have hr := r.isLt; simp [Nat.eq_zero_of_not_pos h0] at hr
    (⟨r.val / lam, Nat.div_lt_of_lt_mul (by linarith [r.isLt])⟩,
     ⟨r.val % lam, Nat.mod_lt r.val hlam⟩)
  left_inv p := by
    ext <;> dsimp
    · rw [mul_comm p.1.val lam, Nat.mul_add_div (Nat.zero_lt_of_lt p.2.isLt),
        Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [mul_comm p.1.val lam, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv r := Fin.ext <| by dsimp; rw [mul_comm (r.val / lam) lam]; exact Nat.div_add_mod _ _

/-- Block-monotone outer domain $\mathcal{Z}^{\mathrm{reg}}_{n, s\lambda, \lambda}$ of vectors in
$\{0, \dots, n\}^{s\lambda}$ that are non-decreasing on each block $J_b$. -/
def regOuterDomain (n s lam : ℕ) : Finset (Fin (s * lam) → Fin (n + 1)) :=
  Finset.univ.filter fun z ↦
    ∀ (b : Fin s) (i j : Fin lam),
      i ≤ j →
        z ⟨b.val * lam + i.val, regOuterDomain_idx_lt b i⟩ ≤
          z ⟨b.val * lam + j.val, regOuterDomain_idx_lt b j⟩

lemma regOuterDomain_def (n s lam : ℕ) :
    regOuterDomain n s lam =
      Finset.univ.filter fun z ↦
        ∀ (b : Fin s) (i j : Fin lam),
          i ≤ j →
            z ⟨b.val * lam + i.val, regOuterDomain_idx_lt b i⟩ ≤
              z ⟨b.val * lam + j.val, regOuterDomain_idx_lt b j⟩ := by rfl

@[simp]
lemma mem_regOuterDomain_iff {n s lam : ℕ} {z : Fin (s * lam) → Fin (n + 1)} :
    z ∈ regOuterDomain n s lam ↔
      ∀ (b : Fin s) (i j : Fin lam),
        i ≤ j →
          z ⟨b.val * lam + i.val, regOuterDomain_idx_lt b i⟩ ≤
            z ⟨b.val * lam + j.val, regOuterDomain_idx_lt b j⟩ := by
  simp [regOuterDomain_def]

lemma regOuterDomain_zero_mem (n s lam : ℕ) : (fun _ ↦ 0) ∈ regOuterDomain n s lam := by
  simp

/-- Exact cardinality $|\mathcal{Z}^{\mathrm{reg}}_{n,s\lambda,\lambda}| =
\binom{n+\lambda}{\lambda}^s$ via `OrderHom.card_fin_eq_choose`. -/
theorem card_regOuterDomain (n s lam : ℕ) :
    (regOuterDomain n s lam).card = ((n + lam).choose lam) ^ s := by
  rw [← Fintype.card_coe]
  let e : { z : Fin (s * lam) → Fin (n + 1) // z ∈ regOuterDomain n s lam } ≃
      (Fin s → (Fin lam →o Fin (n + 1))) :=
    { toFun := fun z b ↦
        { toFun := fun i ↦ z.1 (blockPairEquiv s lam (b, i))
          monotone' := fun i j hij ↦ (mem_regOuterDomain_iff.mp z.2) b i j hij }
      invFun := fun g ↦
        ⟨fun r ↦ g ((blockPairEquiv s lam).symm r).1 ((blockPairEquiv s lam).symm r).2,
         mem_regOuterDomain_iff.mpr fun b i j hij ↦ by
           change g ((blockPairEquiv s lam).symm (blockPairEquiv s lam (b, i))).1
               ((blockPairEquiv s lam).symm (blockPairEquiv s lam (b, i))).2 ≤
             g ((blockPairEquiv s lam).symm (blockPairEquiv s lam (b, j))).1
               ((blockPairEquiv s lam).symm (blockPairEquiv s lam (b, j))).2
           rw [(blockPairEquiv s lam).symm_apply_apply, (blockPairEquiv s lam).symm_apply_apply]
           exact (g b).monotone hij⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun r ↦ by
        change z.1 (blockPairEquiv s lam ((blockPairEquiv s lam).symm r)) = z.1 r
        rw [(blockPairEquiv s lam).apply_symm_apply]
      right_inv := fun g ↦ funext fun b ↦ OrderHom.ext _ _ <| funext fun i ↦ by
        change g ((blockPairEquiv s lam).symm (blockPairEquiv s lam (b, i))).1
            ((blockPairEquiv s lam).symm (blockPairEquiv s lam (b, i))).2 = g b i
        rw [(blockPairEquiv s lam).symm_apply_apply] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    OrderHom.card_fin_eq_choose lam (n + 1), show n + 1 + lam - 1 = n + lam by omega]

/-- Multiplicative lower bound $(n + 1)^{s\lambda} \le (\lambda!)^s
|\mathcal{Z}^{\mathrm{reg}}_{n,s\lambda,\lambda}|$. -/
theorem regOuterDomain_card_mul_ge (n s lam : ℕ) :
    (n + 1) ^ (s * lam) ≤ (lam.factorial) ^ s * (regOuterDomain n s lam).card := by
  have hblk : (n + 1) ^ lam ≤ lam.factorial * (n + lam).choose lam := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc
      (n + 1) ^ lam = ∏ _i ∈ Finset.range lam, (n + 1) := by
        rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range lam, (n + lam - i) :=
        Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
  calc
    (n + 1) ^ (s * lam) = ((n + 1) ^ lam) ^ s := by rw [← pow_mul, mul_comm]
    _ ≤ (lam.factorial * (n + lam).choose lam) ^ s := Nat.pow_le_pow_left hblk s
    _ = (lam.factorial) ^ s * (regOuterDomain n s lam).card := by
      rw [mul_pow, card_regOuterDomain]

/-! ### 2. Regular Outer Realization (`mp:lem:regular-outer-realization`) -/

/-- Lexicographically first syndrome maximizing the restricted fiber size in `regOuterDomain`. -/
noncomputable def regOuterBestSyndrome (n s lam t : ℕ) :
    (Fin t → ℕ) × Fin (outerColorCount (s * lam) t) :=
  let dom := regOuterDomain n s lam
  let img := dom.image (outerSyndrome n (s * lam) t)
  let fiberSize (γ : (Fin t → ℕ) × Fin (outerColorCount (s * lam) t)) : ℕ :=
    (dom.filter fun z ↦ outerSyndrome n (s * lam) t z = γ).card
  let bestLexSet := (img.filter fun γ ↦ fiberSize γ = img.sup fiberSize).map syndromeToLex
  have hne : bestLexSet.Nonempty := by
    obtain ⟨γ, hγ, hγm⟩ := Finset.exists_mem_eq_sup img
      ⟨outerSyndrome n (s * lam) t (fun _ ↦ 0),
        Finset.mem_image_of_mem _ (regOuterDomain_zero_mem n s lam)⟩ fiberSize
    exact ⟨syndromeToLex γ, Finset.mem_map.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, hγm.symm⟩, rfl⟩⟩
  let b := ofLex (bestLexSet.min' hne)
  (ofLex b.1, b.2)

/-- Lexicographically first largest outer syndrome class
$\mathcal{A}^{\mathrm{reg}}_{n,s\lambda,t,\lambda} \subseteq
\mathcal{Z}^{\mathrm{reg}}_{n,s\lambda,\lambda}$. -/
noncomputable def regOuterCodeClass (n s lam t : ℕ) : Finset (Fin (s * lam) → Fin (n + 1)) :=
  (regOuterDomain n s lam).filter fun z ↦
    outerSyndrome n (s * lam) t z = regOuterBestSyndrome n s lam t

lemma regOuterCodeClass_def (n s lam t : ℕ) :
    regOuterCodeClass n s lam t =
      (regOuterDomain n s lam).filter fun z ↦
        outerSyndrome n (s * lam) t z = regOuterBestSyndrome n s lam t := by rfl

@[simp]
lemma mem_regOuterCodeClass_iff {n s lam t : ℕ} {z : Fin (s * lam) → Fin (n + 1)} :
    z ∈ regOuterCodeClass n s lam t ↔
      z ∈ regOuterDomain n s lam ∧
        outerSyndrome n (s * lam) t z = regOuterBestSyndrome n s lam t := by
  simp [regOuterCodeClass_def]

theorem regOuterCodeClass_subset (n s lam t : ℕ) :
    regOuterCodeClass n s lam t ⊆ regOuterDomain n s lam := by
  rw [regOuterCodeClass_def]
  exact Finset.filter_subset _ _

/-- Pairwise disjointness of projected balls on
$\mathcal{A}^{\mathrm{reg}}_{n,s\lambda,t,\lambda}$ for $2t \le s\lambda$
(`mp:lem:regular-outer-realization`). -/
theorem regOuterCodeClass_disjoint {n s lam t : ℕ} (hr : 2 * t ≤ s * lam) :
    (regOuterCodeClass n s lam t : Set (Fin (s * lam) → Fin (n + 1))).Pairwise fun z z' ↦
      Disjoint (projectedOuterSet n (s * lam) t z) (projectedOuterSet n (s * lam) t z') :=
  fun _ hz _ hz' hne ↦
    outerSyndrome_fiber_disjoint hr hne
      ((mem_regOuterCodeClass_iff.mp hz).2.trans (mem_regOuterCodeClass_iff.mp hz').2.symm)

/-- Pigeonhole size lower bound (`mp:lem:regular-outer-realization`): for $t \le s\lambda$,
$(n + 1)^{s\lambda - t} \le (\lambda!)^s B_{s\lambda,t} Q_{s\lambda,t}
|\mathcal{A}^{\mathrm{reg}}_{n,s\lambda,t,\lambda}|$. -/
theorem regOuterCodeClass_card_mul_ge {n s lam t : ℕ} (ht : t ≤ s * lam) :
    (n + 1) ^ (s * lam - t) ≤
      (lam.factorial) ^ s * outerColorCount (s * lam) t * outerMomentConst (s * lam) t *
        (regOuterCodeClass n s lam t).card := by
  let dom := regOuterDomain n s lam
  let img := dom.image (outerSyndrome n (s * lam) t)
  let fiber (γ : (Fin t → ℕ) × Fin (outerColorCount (s * lam) t)) :
      Finset (Fin (s * lam) → Fin (n + 1)) :=
    dom.filter fun z ↦ outerSyndrome n (s * lam) t z = γ
  have hbest : (regOuterCodeClass n s lam t).card = img.sup fun γ ↦ (fiber γ).card := by
    rw [regOuterCodeClass_def]
    change (fiber (regOuterBestSyndrome n s lam t)).card = _
    unfold regOuterBestSyndrome
    set bestSet := (img.filter fun γ ↦ (fiber γ).card = img.sup fun γ' ↦ (fiber γ').card).map
      syndromeToLex
    have hne : bestSet.Nonempty := by
      obtain ⟨γ₀, hγ₀, hγm⟩ := Finset.exists_mem_eq_sup img
        ⟨outerSyndrome n (s * lam) t (fun _ ↦ 0),
          Finset.mem_image_of_mem _ (regOuterDomain_zero_mem n s lam)⟩
        (fun γ ↦ (fiber γ).card)
      exact ⟨syndromeToLex γ₀,
        Finset.mem_map.mpr ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀, hγm.symm⟩, rfl⟩⟩
    rcases Finset.mem_map.mp (bestSet.min'_mem hne) with ⟨γ₁, hγ₁, hγ₁eq⟩
    exact (show (ofLex (ofLex (bestSet.min' hne)).1, (ofLex (bestSet.min' hne)).2) = γ₁ by
      rw [← hγ₁eq]; rfl) ▸ (Finset.mem_filter.mp hγ₁).2
  have hsum : ∑ γ ∈ img, (fiber γ).card = dom.card := by
    rw [← Finset.card_biUnion fun γ₁ _ γ₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2),
      show img.biUnion fiber = dom by
        ext z
        simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hz, _⟩ ↦ hz,
          fun hz ↦ ⟨outerSyndrome n (s * lam) t z, Finset.mem_image_of_mem _ hz, hz, rfl⟩⟩]
  have himg : img.card ≤
      outerColorCount (s * lam) t * outerMomentConst (s * lam) t * (n + 1) ^ t :=
    (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ dom))).trans
      (card_image_outerSyndrome_le n (s * lam) t)
  have hdom : dom.card ≤
      outerColorCount (s * lam) t * outerMomentConst (s * lam) t * (n + 1) ^ t *
        (regOuterCodeClass n s lam t).card := by
    calc
      dom.card = ∑ γ ∈ img, (fiber γ).card := hsum.symm
      _ ≤ ∑ _γ ∈ img, (regOuterCodeClass n s lam t).card :=
        Finset.sum_le_sum fun γ hγ ↦ hbest ▸ Finset.le_sup (f := fun γ' ↦ (fiber γ').card) hγ
      _ = img.card * (regOuterCodeClass n s lam t).card := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ outerColorCount (s * lam) t * outerMomentConst (s * lam) t * (n + 1) ^ t *
            (regOuterCodeClass n s lam t).card :=
        Nat.mul_le_mul_right _ himg
  have hmul : (n + 1) ^ (s * lam - t) * (n + 1) ^ t ≤
      ((lam.factorial) ^ s * outerColorCount (s * lam) t * outerMomentConst (s * lam) t *
        (regOuterCodeClass n s lam t).card) * (n + 1) ^ t := by
    calc
      (n + 1) ^ (s * lam - t) * (n + 1) ^ t = (n + 1) ^ (s * lam) := by
        rw [← pow_add, Nat.sub_add_cancel ht]
      _ ≤ (lam.factorial) ^ s * dom.card := regOuterDomain_card_mul_ge n s lam
      _ ≤ (lam.factorial) ^ s *
            (outerColorCount (s * lam) t * outerMomentConst (s * lam) t * (n + 1) ^ t *
              (regOuterCodeClass n s lam t).card) := Nat.mul_le_mul_left _ hdom
      _ = ((lam.factorial) ^ s * outerColorCount (s * lam) t * outerMomentConst (s * lam) t *
            (regOuterCodeClass n s lam t).card) * (n + 1) ^ t := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.succ_pos n) t)

lemma regTotalLen_eq (k s lam : ℕ) :
    profileLen (regProfile (k + s) lam) = k * lam + s * lam := by
  rw [profileLen_regProfile, Nat.add_mul]

private def interleaveRegFun {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) (p : Fin (profileLen (regProfile (k + s) lam))) : Fin (k + s) :=
  match hw : gapWordFn z (finCongr (regTotalLen_eq k s lam) p) with
  | none =>
    (x.1 ⟨((gapWord (k * lam) (s * lam) z).take p.val).count none,
      (count_none_take_lt_of_eq_none z hw).trans_eq (profileLen_regProfile k lam).symm⟩).castAdd s
  | some m =>
    ⟨k + m / lam, by
      have hm := gapWordFn_some_lt z hw
      have hdiv : m / lam < s := Nat.div_lt_of_lt_mul (by linarith)
      omega⟩

private lemma interleaveRegFun_of_none {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) {p : Fin (profileLen (regProfile (k + s) lam))}
    (hw : gapWordFn z (finCongr (regTotalLen_eq k s lam) p) = none) :
    interleaveRegFun z x p =
      (x.1 ⟨((gapWord (k * lam) (s * lam) z).take p.val).count none,
        (count_none_take_lt_of_eq_none z hw).trans_eq
          (profileLen_regProfile k lam).symm⟩).castAdd s := by
  unfold interleaveRegFun
  split
  · rfl
  · rename_i h; rw [hw] at h; cases h

private lemma interleaveRegFun_of_some {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) {p : Fin (profileLen (regProfile (k + s) lam))} {m : ℕ}
    (hw : gapWordFn z (finCongr (regTotalLen_eq k s lam) p) = some m) :
    (interleaveRegFun z x p).val = k + m / lam := by
  unfold interleaveRegFun
  split
  · rename_i h; rw [hw] at h; cases h
  · rename_i m' h; rw [hw] at h; cases Option.some.inj h; rfl

private lemma interleaveRegFun_lt_iff {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) (p : Fin (profileLen (regProfile (k + s) lam))) :
    (interleaveRegFun z x p).val < k ↔
      gapWordFn z (finCongr (regTotalLen_eq k s lam) p) = none := by
  cases hw : gapWordFn z (finCongr (regTotalLen_eq k s lam) p) with
  | none => rw [interleaveRegFun_of_none z x hw]; simp
  | some m => rw [interleaveRegFun_of_some z x hw]; simp

private lemma interleaveRegFun_data_orderEmb {k s lam : ℕ}
    (z : Fin (s * lam) → Fin (k * lam + 1)) (x : RegMultiPerm k lam)
    (i : Fin (profileLen (regProfile k lam))) :
    let S := Finset.univ.filter fun q : Fin (k * lam + s * lam) ↦ gapWordFn z q = none
    have hS : S.card = profileLen (regProfile k lam) := by
      rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord, profileLen_regProfile]
    interleaveRegFun z x ((finCongr (regTotalLen_eq k s lam)).symm (S.orderEmbOfFin hS i)) =
      (x.1 i).castAdd s := by
  intro S hS
  set e := finCongr (regTotalLen_eq k s lam)
  have hpS := Finset.orderEmbOfFin_mem S hS i
  have hnone : gapWordFn z (e (e.symm (S.orderEmbOfFin hS i))) = none := by
    rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hpS).2
  have hcnt : ((gapWord (k * lam) (s * lam) z).take
      (e.symm (S.orderEmbOfFin hS i)).val).count none = i.val := by
    change ((gapWord (k * lam) (s * lam) z).take (S.orderEmbOfFin hS i).val).count none = i.val
    rw [count_none_take_gapWord, card_filter_lt_eq_rank S hpS]
    exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply ⟨i.val, hS.symm ▸ i.isLt⟩)
  rw [interleaveRegFun_of_none z x hnone]
  exact congrArg (Fin.castAdd s ∘ x.1) (Fin.ext hcnt)

private lemma symCount_interleaveRegFun {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) (c : Fin (k + s)) :
    symCount (interleaveRegFun z x) c = regProfile (k + s) lam c := by
  set e := finCongr (regTotalLen_eq k s lam)
  rw [regProfile_apply]
  by_cases hc : c.val < k
  · let a : Fin k := ⟨c.val, hc⟩
    have hca : a.castAdd s = c := Fin.ext rfl
    have hxa_cnt : symCount x.1 a = lam := (x.2 a).trans (regProfile_apply k lam a)
    rw [← hca]
    refine Eq.trans ?_ hxa_cnt
    rw [symCount_def, symCount_def]
    set S := Finset.univ.filter fun q : Fin (k * lam + s * lam) ↦ gapWordFn z q = none
    have hScard : S.card = profileLen (regProfile k lam) := by
      rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord, profileLen_regProfile]
    symm
    refine Finset.card_bij (fun i _ ↦ e.symm (S.orderEmbOfFin hScard i))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ (S.orderEmbOfFin hScard).injective (e.symm.injective h))
      (fun p hp ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [interleaveRegFun_data_orderEmb z x i, (Finset.mem_filter.mp hi).2]
    · have hp_val := (Finset.mem_filter.mp hp).2
      have hnone : gapWordFn z (e p) = none :=
        (interleaveRegFun_lt_iff z x p).mp (hp_val ▸ hc)
      have hpS : e p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
      let i := (S.orderIsoOfFin hScard).symm ⟨e p, hpS⟩
      have hi_emb : S.orderEmbOfFin hScard i = e p :=
        mpOrderEmbOfFin_symm_apply S hScard ⟨e p, hpS⟩
      have hval := interleaveRegFun_data_orderEmb z x i
      dsimp only at hval
      rw [hi_emb, e.symm_apply_apply, hp_val] at hval
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Fin.castAdd_injective k s hval).symm⟩, by simp [hi_emb]⟩
  · let b : Fin s := ⟨c.val - k, by omega⟩
    refine Eq.trans ?_ (Fintype.card_fin lam)
    rw [symCount_def, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (i : Fin lam) _ ↦ e.symm (markerPos z (blockPairEquiv s lam (b, i))))
      (fun i _ ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      have hm : gapWordFn z (e (e.symm (markerPos z (blockPairEquiv s lam (b, i))))) =
          some (blockPairEquiv s lam (b, i)).val := by
        rw [e.apply_symm_apply]; exact gapWordFn_markerPos z (blockPairEquiv s lam (b, i))
      rw [interleaveRegFun_of_some z x hm]
      have hdiv : (b.val * lam + i.val) / lam = b.val := by
        rw [mul_comm b.val lam, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt),
          Nat.div_eq_of_lt i.isLt, add_zero]
      change k + (b.val * lam + i.val) / lam = c.val
      rw [hdiv]; dsimp [b]; omega
    · have hpair := (blockPairEquiv s lam).injective
        (markerPos_injective z (e.symm.injective h))
      exact (Prod.mk.inj hpair).2
    · have hp_eq := (Finset.mem_filter.mp hp).2
      cases hw : gapWordFn z (e p) with
      | none =>
        have hlt := (interleaveRegFun_lt_iff z x p).mpr hw
        rw [hp_eq] at hlt
        exact absurd hlt hc
      | some m =>
        have hm_lt := gapWordFn_some_lt z hw
        have hval := interleaveRegFun_of_some z x hw
        rw [hp_eq] at hval
        have hm_div : m / lam = b.val := by dsimp [b]; omega
        have hlam_pos : 0 < lam := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hm_lt
        let i : Fin lam := ⟨m % lam, Nat.mod_lt m hlam_pos⟩
        have hbp : blockPairEquiv s lam (b, i) = ⟨m, hm_lt⟩ := Fin.ext <| by
          change b.val * lam + m % lam = m
          rw [← hm_div, mul_comm (m / lam) lam, Nat.div_add_mod]
        have hp_pos : e p = markerPos z ⟨m, hm_lt⟩ :=
          (gapWordFn_eq_some_iff z (e p) ⟨m, hm_lt⟩).mp hw
        exact ⟨i, Finset.mem_univ _, by simp [hbp, ← hp_pos]⟩

/-- Regular block-interleaving $\mathrm{Int}^{\mathrm{reg}}_z(x) \in \mathcal{M}_{k+s,\lambda}$
replacing the $i$-th `none` of $W_n(z)$ with $x_i$ and each formal marker $j \in J_b$ with
$k + b$ (`mp:eq:regular-lift-interleaving`). -/
def interleaveReg {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) : RegMultiPerm (k + s) lam :=
  ⟨interleaveRegFun z x, symCount_interleaveRegFun z x⟩

lemma interleaveReg_def {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) :
    (interleaveReg z x).1 = fun p ↦
      match hw : gapWordFn z (finCongr (regTotalLen_eq k s lam) p) with
      | none =>
        (x.1 ⟨((gapWord (k * lam) (s * lam) z).take p.val).count none,
          (count_none_take_lt_of_eq_none z hw).trans_eq
            (profileLen_regProfile k lam).symm⟩).castAdd s
      | some m =>
        ⟨k + m / lam, by
          have hm := gapWordFn_some_lt z hw
          have hdiv : m / lam < s := Nat.div_lt_of_lt_mul (by linarith)
          omega⟩ := by rfl

theorem interleaveReg_val_lt_iff {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) (p : Fin (profileLen (regProfile (k + s) lam))) :
    ((interleaveReg z x).1 p).val < k ↔
      gapWordFn z (finCongr (regTotalLen_eq k s lam) p) = none :=
  interleaveRegFun_lt_iff z x p

theorem interleaveReg_data_orderEmb {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) (i : Fin (profileLen (regProfile k lam))) :
    let S := Finset.univ.filter fun q : Fin (k * lam + s * lam) ↦ gapWordFn z q = none
    have hS : S.card = profileLen (regProfile k lam) := by
      rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord, profileLen_regProfile]
    (interleaveReg z x).1 ((finCongr (regTotalLen_eq k s lam)).symm (S.orderEmbOfFin hS i)) =
      (x.1 i).castAdd s :=
  interleaveRegFun_data_orderEmb z x i

/-- Restricting $\mathrm{Int}^{\mathrm{reg}}_z(x)$ to $[k]$ recovers $x$
(`mp:eq:regular-lift-interleaving`, Part 2). -/
theorem interleaveReg_filterSeq {k s lam : ℕ} (z : Fin (s * lam) → Fin (k * lam + 1))
    (x : RegMultiPerm k lam) :
    filterSeq (interleaveReg z x).1 (fun a : Fin (k + s) ↦ a.val < k) =
      (List.ofFn x.1).map (Fin.castAdd s) := by
  set e := finCongr (regTotalLen_eq k s lam)
  have hsub : filterSeq (interleaveReg z x).1 (fun a : Fin (k + s) ↦ a.val < k) =
      List.ofFn (subseq (interleaveReg z x).1
        (Finset.univ.filter fun p ↦ ((interleaveReg z x).1 p).val < k)) := by
    have hsort : ∀ {m : ℕ} (S : Finset (Fin m)) (f : Fin m → Fin (k + s)),
        List.ofFn (subseq f S) = ((List.finRange m).filter (fun i ↦ decide (i ∈ S))).map f :=
      fun {m} S f ↦ by
        have hs : S.sort (· ≤ ·) = (List.finRange m).filter (fun i ↦ decide (i ∈ S)) :=
          ((List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·))
            ((List.nodup_finRange m).filter _)).mpr fun i ↦ by simp).eq_of_pairwise'
            (S.pairwise_sort (· ≤ ·)) (((List.pairwise_lt_finRange m).filter _).imp le_of_lt)
        rw [← hs, List.ofFn_eq_map, ← Finset.listMap_orderEmbOfFin_finRange S rfl, List.map_map]
        rfl
    rw [hsort, filterSeq_def, List.ofFn_eq_map, List.filter_map]; simp; rfl
  rw [hsub]
  set S₀ := Finset.univ.filter fun p : Fin (profileLen (regProfile (k + s) lam)) ↦
    ((interleaveReg z x).1 p).val < k
  set S := Finset.univ.filter fun q : Fin (k * lam + s * lam) ↦ gapWordFn z q = none
  have hScard : S.card = profileLen (regProfile k lam) := by
    rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord, profileLen_regProfile]
  have hS₀_img : S₀.map (Fin.castOrderIso (regTotalLen_eq k s lam)).toEmbedding = S := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S₀, S]
    refine ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ (interleaveRegFun_lt_iff z x p).mp hp, fun hq ↦ ?_⟩
    have hq' : gapWordFn z (e (e.symm q)) = none := by rwa [e.apply_symm_apply]
    exact ⟨e.symm q, (interleaveRegFun_lt_iff z x (e.symm q)).mpr hq', e.apply_symm_apply q⟩
  have hS₀card : S₀.card = profileLen (regProfile k lam) := by
    rw [← hScard, ← hS₀_img, Finset.card_map]
  have hord : S₀.orderEmbOfFin hS₀card =
      (S.orderEmbOfFin hScard).trans
        (Fin.castOrderIso (regTotalLen_eq k s lam)).symm.toOrderEmbedding := by
    symm
    refine Finset.orderEmbOfFin_unique' hS₀card fun i ↦ ?_
    have hi : S.orderEmbOfFin hScard i ∈
        S₀.map (Fin.castOrderIso (regTotalLen_eq k s lam)).toEmbedding :=
      hS₀_img.symm ▸ Finset.orderEmbOfFin_mem S hScard i
    obtain ⟨p, hp, hpq⟩ := Finset.mem_map.mp hi
    have hpe : (Fin.castOrderIso (regTotalLen_eq k s lam)).symm (S.orderEmbOfFin hScard i) = p :=
      (Fin.castOrderIso (regTotalLen_eq k s lam)).symm_apply_eq.mpr hpq.symm
    exact hpe ▸ hp
  refine List.ext_getElem (by simp [hS₀card]) fun i hi₁ _ ↦ ?_
  have hi : i < profileLen (regProfile k lam) := by simpa [hS₀card] using hi₁
  rw [List.getElem_ofFn, subseq_apply, List.getElem_map, List.getElem_ofFn,
    mpOrderEmbOfFin_cast S₀ rfl hS₀card ⟨i, by simpa using hi₁⟩ ⟨i, hi⟩ rfl, hord]
  exact interleaveRegFun_data_orderEmb z x ⟨i, hi⟩

/-- Any encoder of the form $x \mapsto \mathrm{Int}^{\mathrm{reg}}_{z(x)}(x)$ is strictly
$\lambda$-regular systematic. -/
theorem interleaveReg_isStrictRegSystematic {k s lam : ℕ}
    (zFn : RegMultiPerm k lam → (Fin (s * lam) → Fin (k * lam + 1))) :
    IsStrictRegSystematic (fun x ↦ interleaveReg (zFn x) x) :=
  isStrictRegSystematic_of_filterSeq fun x ↦ interleaveReg_filterSeq (zFn x) x

private lemma gapBlock_eq (n r : ℕ) (z : Fin r → Fin (n + 1)) (a : ℕ) :
    gapBlock n r z a = ((List.finRange r).filter fun j : Fin r ↦ decide ((z j).val = a)).map
      (fun j : Fin r ↦ some j.val) ++ if a < n then [none] else [] := rfl

private lemma gapWord_eq (n r : ℕ) (z : Fin r → Fin (n + 1)) :
    gapWord n r z = (List.range (n + 1)).flatMap (gapBlock n r z) := rfl

private lemma markerPos_lt_of_le_of_lt {n r : ℕ} (z : Fin r → Fin (n + 1)) {j₁ j₂ : Fin r}
    (hz : z j₁ ≤ z j₂) (hj : j₁ < j₂) : markerPos z j₁ < markerPos z j₂ := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · by_contra hge
    have hle : (markerPos z j₂).val ≤ (markerPos z j₁).val := Nat.le_of_not_lt hge
    have hsub : List.Sublist ((gapWord n r z).take (markerPos z j₂).val)
        ((gapWord n r z).take (markerPos z j₁).val) := by
      rw [show (gapWord n r z).take (markerPos z j₂).val =
        ((gapWord n r z).take (markerPos z j₁).val).take (markerPos z j₂).val by
          rw [List.take_take, Nat.min_eq_left hle]]
      exact List.take_sublist _ _
    have hcnt := List.Sublist.count_le none hsub
    rw [count_none_take_of_gapWord_getElem z j₂
          (by rw [length_gapWord]; exact (markerPos z j₂).isLt) (gapWordFn_markerPos z j₂),
        count_none_take_of_gapWord_getElem z j₁
          (by rw [length_gapWord]; exact (markerPos z j₁).isLt) (gapWordFn_markerPos z j₁)] at hcnt
    exact not_lt_of_ge hcnt hlt
  · set a := (z j₁).val
    have ha₂ : (z j₂).val = a := congrArg Fin.val heq.symm
    have hrange : List.range (n + 1) =
        List.range a ++ a :: (List.range (n - a)).map (a + 1 + ·) := by
      rw [show n + 1 = a + (n - a + 1) by have := (z j₁).isLt; omega, List.range_add,
        List.range_succ_eq_map, List.map_cons, List.map_map]; simp [Function.comp_def]; omega
    set pref := (List.range a).flatMap (gapBlock n r z)
    set flt := (List.finRange r).filter (fun k : Fin r ↦ decide ((z k).val = a))
    set mid := flt.map (fun k : Fin r ↦ (some k.val : OuterSym))
    set tail := (if a < n then ([none] : List OuterSym) else []) ++
      ((List.range (n - a)).map (a + 1 + ·)).flatMap (gapBlock n r z)
    have hdecomp : gapWord n r z = pref ++ (mid ++ tail) := by
      rw [gapWord_eq, hrange, List.flatMap_append, List.flatMap_cons]
      simp [pref, mid, flt, tail, gapBlock_eq]
    have hnot : ∀ j : Fin r, (z j).val = a → some j.val ∉ pref := fun j hzj hm ↦ by
      rcases List.mem_flatMap.mp hm with ⟨b, hb, hmb⟩
      have hbr : b < a := List.mem_range.mp hb
      rw [gapBlock_eq, List.mem_append] at hmb
      rcases hmb with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨k, hk, hkeq⟩
        have hkz : (z k).val = b := of_decide_eq_true (List.mem_filter.mp hk).2
        have hkj : k = j := Fin.ext (Option.some.inj hkeq)
        subst hkj; omega
      · split_ifs at h2 <;> simp at h2
    have hmem : ∀ j : Fin r, (z j).val = a → some j.val ∈ mid := fun j hzj ↦
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hzj]⟩, rfl⟩
    have hidx : ∀ j : Fin r, (z j).val = a →
        (markerPos z j).val = pref.length + mid.idxOf (some j.val) := fun j hzj ↦ by
      change (gapWord n r z).idxOf (some j.val) = _
      rw [hdecomp, List.idxOf_append_of_notMem (hnot j hzj),
        List.idxOf_append_of_mem (hmem j hzj)]
    rw [Fin.lt_def, hidx j₁ rfl, hidx j₂ ha₂]
    refine Nat.add_lt_add_left ?_ _
    have hi₁ : mid.idxOf (some j₁.val) < mid.length :=
      List.idxOf_lt_length_of_mem (hmem j₁ rfl)
    have hi₂ : mid.idxOf (some j₂.val) < mid.length :=
      List.idxOf_lt_length_of_mem (hmem j₂ ha₂)
    have hg₁ := List.getElem_idxOf hi₁
    have hg₂ := List.getElem_idxOf hi₂
    rw [List.length_map] at hi₁ hi₂
    rw [List.getElem_map] at hg₁ hg₂
    have hf₁ : flt[mid.idxOf (some j₁.val)] = j₁ := Fin.ext (Option.some.inj hg₁)
    have hf₂ : flt[mid.idxOf (some j₂.val)] = j₂ := Fin.ext (Option.some.inj hg₂)
    have hpw : flt.Pairwise (· < ·) := (List.pairwise_lt_finRange r).filter _
    rcases lt_trichotomy (mid.idxOf (some j₁.val)) (mid.idxOf (some j₂.val)) with h | he | h
    · exact h
    · have hopt := congrArg (fun idx ↦ flt[idx]?) he
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, hf₁, hf₂] at hopt
      exact absurd (Option.some.inj hopt) hj.ne
    · have hlt' := List.pairwise_iff_getElem.mp hpw _ _ hi₂ hi₁ h
      rw [hf₁, hf₂] at hlt'
      exact absurd hlt' (lt_asymm hj)

/-- **Stable-Lift Interleaving Identity** (`mp:eq:regular-lift-interleaving`, Part 3):
for $z \in \mathcal{Z}^{\mathrm{reg}}_{k\lambda, s\lambda, \lambda}$,
$\mathrm{Lift}(\mathrm{Int}^{\mathrm{reg}}_z(x)) = \mathrm{Int}_z(\mathrm{Lift}(x))$. -/
theorem interleaveReg_stableLift {k s lam : ℕ} {z : Fin (s * lam) → Fin (k * lam + 1)}
    (hz : z ∈ regOuterDomain (k * lam) s lam) (x : RegMultiPerm k lam) :
    (finCongr (regTotalLen_eq k s lam)).permCongr (stableLift (interleaveReg z x).1) =
      interleavePerm z ((finCongr (profileLen_regProfile k lam)).permCongr (stableLift x.1)) := by
  set eTot := finCongr (regTotalLen_eq k s lam)
  set eMsg := finCongr (profileLen_regProfile k lam)
  set μ := eMsg.permCongr (stableLift x.1)
  suffices h : eTot.symm.permCongr (interleavePerm z μ) = stableLift (interleaveReg z x).1 by
    rw [← h]; ext i; simp
  refine eq_stableLift_of_lt_iff (interleaveReg z x).1 fun p q ↦ ?_
  change interleavePerm z μ (eTot p) < interleavePerm z μ (eTot q) ↔
    interleaveRegFun z x p < interleaveRegFun z x q ∨
      (interleaveRegFun z x p = interleaveRegFun z x q ∧ p < q)
  rw [interleavePerm_apply, interleavePerm_apply]
  cases hp : gapWordFn z (eTot p) <;> cases hq : gapWordFn z (eTot q)
  · rw [interleaveFun_of_none z μ hp, interleaveFun_of_none z μ hq,
      interleaveRegFun_of_none z x hp, interleaveRegFun_of_none z x hq]
    set S := Finset.univ.filter fun r : Fin (k * lam + s * lam) ↦ gapWordFn z r = none
    have hpS : eTot p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hqS : eTot q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    set ip : Fin (profileLen (regProfile k lam)) :=
      ⟨((gapWord (k * lam) (s * lam) z).take p.val).count none,
        (count_none_take_lt_of_eq_none z hp).trans_eq (profileLen_regProfile k lam).symm⟩
    set iq : Fin (profileLen (regProfile k lam)) :=
      ⟨((gapWord (k * lam) (s * lam) z).take q.val).count none,
        (count_none_take_lt_of_eq_none z hq).trans_eq (profileLen_regProfile k lam).symm⟩
    have hip_rank : ip.val = ((S.orderIsoOfFin rfl).symm ⟨eTot p, hpS⟩).val := by
      change ((gapWord (k * lam) (s * lam) z).take (eTot p).val).count none = _
      rw [count_none_take_gapWord, card_filter_lt_eq_rank S hpS]
    have hiq_rank : iq.val = ((S.orderIsoOfFin rfl).symm ⟨eTot q, hqS⟩).val := by
      change ((gapWord (k * lam) (s * lam) z).take (eTot q).val).count none = _
      rw [count_none_take_gapWord, card_filter_lt_eq_rank S hqS]
    have hpq_iff : ip < iq ↔ p < q := by
      rw [Fin.lt_def, hip_rank, hiq_rank, ← Fin.lt_def, (S.orderIsoOfFin rfl).symm.lt_iff_lt]
      exact Iff.rfl
    have hcast_lt : ∀ a b : Fin k, a.castAdd s < b.castAdd s ↔ a < b := fun _ _ ↦ Iff.rfl
    have hcast_eq : ∀ a b : Fin k, a.castAdd s = b.castAdd s ↔ a = b :=
      fun _ _ ↦ (Fin.castAdd_injective k s).eq_iff
    have hμ_lt : (μ (eMsg ip)).castAdd (s * lam) < (μ (eMsg iq)).castAdd (s * lam) ↔
        stableLift x.1 ip < stableLift x.1 iq := by
      simp only [Fin.lt_def, μ, eMsg, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    change (μ (eMsg ip)).castAdd (s * lam) < (μ (eMsg iq)).castAdd (s * lam) ↔
      (x.1 ip).castAdd s < (x.1 iq).castAdd s ∨
        ((x.1 ip).castAdd s = (x.1 iq).castAdd s ∧ p < q)
    rw [hμ_lt, stableLift_lt_iff, hcast_lt, hcast_eq, hpq_iff]
  · rename_i m
    have h1 : (interleaveFun z μ (eTot p)).val < k * lam := by
      rw [interleaveFun_of_none z μ hp]; simp
    have h2 := interleaveFun_of_some z μ hq
    have h3 : (interleaveRegFun z x p).val < k := (interleaveRegFun_lt_iff z x p).mpr hp
    have h4 := interleaveRegFun_of_some z x hq
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff, h2, h4]
    exact iff_of_true (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
      (Or.inl (Nat.lt_of_lt_of_le h3 (Nat.le_add_right _ _)))
  · rename_i m
    have h1 := interleaveFun_of_some z μ hp
    have h2 : (interleaveFun z μ (eTot q)).val < k * lam := by
      rw [interleaveFun_of_none z μ hq]; simp
    have h3 := interleaveRegFun_of_some z x hp
    have h4 : (interleaveRegFun z x q).val < k := (interleaveRegFun_lt_iff z x q).mpr hq
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff, h1, h3]
    refine iff_of_false (not_lt_of_ge (h2.le.trans (Nat.le_add_right _ _))) ?_
    rintro (h | ⟨h, -⟩)
    · exact not_lt_of_ge (h4.le.trans (Nat.le_add_right _ _)) h
    · exact (h4.trans_le (Nat.le_add_right _ _)).ne h.symm
  · rename_i m₁ m₂
    have hm₁ := gapWordFn_some_lt z hp
    have hm₂ := gapWordFn_some_lt z hq
    have h1 := interleaveFun_of_some z μ hp
    have h2 := interleaveFun_of_some z μ hq
    have h3 := interleaveRegFun_of_some z x hp
    have h4 := interleaveRegFun_of_some z x hq
    have hlam : 0 < lam := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hm₁
    have hdiv₁ : m₁ / lam < s := Nat.div_lt_of_lt_mul (by linarith)
    have hdiv₂ : m₂ / lam < s := Nat.div_lt_of_lt_mul (by linarith)
    rw [Fin.lt_def, h1, h2, Fin.lt_def, h3, h4, Fin.ext_iff, h3, h4]
    by_cases hdiv : m₁ / lam = m₂ / lam
    · let b : Fin s := ⟨m₁ / lam, hdiv₁⟩
      let i₁ : Fin lam := ⟨m₁ % lam, Nat.mod_lt m₁ hlam⟩
      let i₂ : Fin lam := ⟨m₂ % lam, Nat.mod_lt m₂ hlam⟩
      have hj₁ : (⟨m₁, hm₁⟩ : Fin (s * lam)) =
          ⟨b.val * lam + i₁.val, regOuterDomain_idx_lt b i₁⟩ :=
        Fin.ext <| by dsimp [b, i₁]; rw [mul_comm (m₁ / lam) lam, Nat.div_add_mod]
      have hj₂ : (⟨m₂, hm₂⟩ : Fin (s * lam)) =
          ⟨b.val * lam + i₂.val, regOuterDomain_idx_lt b i₂⟩ :=
        Fin.ext <| by dsimp [b, i₂]; rw [hdiv, mul_comm (m₂ / lam) lam, Nat.div_add_mod]
      have hp_pos : eTot p = markerPos z ⟨m₁, hm₁⟩ :=
        (gapWordFn_eq_some_iff z (eTot p) ⟨m₁, hm₁⟩).mp hp
      have hq_pos : eTot q = markerPos z ⟨m₂, hm₂⟩ :=
        (gapWordFn_eq_some_iff z (eTot q) ⟨m₂, hm₂⟩).mp hq
      have hmono : ∀ a₁ a₂ : Fin lam, a₁ < a₂ →
          markerPos z ⟨b.val * lam + a₁.val, regOuterDomain_idx_lt b a₁⟩ <
            markerPos z ⟨b.val * lam + a₂.val, regOuterDomain_idx_lt b a₂⟩ := fun a₁ a₂ ha ↦
        markerPos_lt_of_le_of_lt z ((mem_regOuterDomain_iff.mp hz) b a₁ a₂ ha.le)
          (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left ha _))
      have hpq_iff : p < q ↔ i₁ < i₂ := by
        have hepq : p < q ↔ markerPos z ⟨b.val * lam + i₁.val, regOuterDomain_idx_lt b i₁⟩ <
            markerPos z ⟨b.val * lam + i₂.val, regOuterDomain_idx_lt b i₂⟩ := by
          rw [← hj₁, ← hj₂, ← hp_pos, ← hq_pos]; rfl
        rw [hepq]
        refine ⟨fun hlt ↦ ?_, hmono i₁ i₂⟩
        rcases lt_trichotomy i₁ i₂ with h | heq | h
        · exact h
        · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
        · exact absurd (hmono i₂ i₁ h) (lt_asymm hlt)
      have hm_iff : m₁ < m₂ ↔ i₁ < i₂ := by
        have he1 : m₁ = b.val * lam + m₁ % lam := congrArg Fin.val hj₁
        have he2 : m₂ = b.val * lam + m₂ % lam := congrArg Fin.val hj₂
        change m₁ < m₂ ↔ m₁ % lam < m₂ % lam
        omega
      simp [hdiv, hm_iff, hpq_iff]
    · constructor
      · intro hlt
        have hlt_m : m₁ < m₂ := by omega
        have hd_le : m₁ / lam ≤ m₂ / lam := Nat.div_le_div_right hlt_m.le
        exact Or.inl (by omega)
      · rintro (hlt | ⟨heq, _⟩)
        · have hd_lt : m₁ / lam < m₂ / lam := by omega
          have h1' : m₁ < (m₁ / lam + 1) * lam := by
            have hd := Nat.div_add_mod m₁ lam
            rw [mul_comm] at hd
            have := Nat.mod_lt m₁ hlam
            nlinarith
          have h2' : (m₁ / lam + 1) * lam ≤ m₂ := by
            have hd := Nat.div_add_mod m₂ lam
            rw [mul_comm] at hd
            have : (m₁ / lam + 1) * lam ≤ (m₂ / lam) * lam := Nat.mul_le_mul_right lam hd_lt
            omega
          omega
        · omega

private lemma pidDescendantsExact_permCongr {m₁ m₂ s : ℕ} (h : m₁ = m₂)
    {π : Equiv.Perm (Fin m₁)} {τ : Equiv.Perm (Fin (m₁ - s))}
    (hτ : τ ∈ pidDescendantsExact s π) :
    (finCongr (congrArg (· - s) h)).permCongr τ ∈
      pidDescendantsExact s ((finCongr h).permCongr π) := by
  subst h
  have hid : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), (finCongr (rfl : n = n)).permCongr σ = σ :=
    fun _ ↦ by ext; rfl
  rwa [hid, hid]

/-- **Regular Outer Projection under PID** (`mp:eq:regular-outer-projection`):
if $z \in \mathcal{Z}^{\mathrm{reg}}_{k\lambda, s\lambda, \lambda}$ and $y$ is obtained from
$\mathrm{Int}^{\mathrm{reg}}_z(x)$ after $d \le t$ PIDs, then
$\Theta_{k\lambda}(\mathrm{Lift}(y)) \in \mathcal{T}_{\le t}(z)$. -/
theorem interleaveReg_thetaProj_pid_mem {k s lam t d : ℕ} (hd : d ≤ t)
    {z : Fin (s * lam) → Fin (k * lam + 1)} (hz : z ∈ regOuterDomain (k * lam) s lam)
    (x : RegMultiPerm k lam) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsExact d (interleaveReg z x).1) :
    thetaProj (k * lam) y.stdPerm ∈ projectedOuterSet (k * lam) (s * lam) t z := by
  have h1 := stableLift_delPID_mem hy
  have h2 := pidDescendantsExact_permCongr (regTotalLen_eq k s lam) h1
  rw [interleaveReg_stableLift hz x] at h2
  have hproj := thetaProj_mem_projectedOuterSet hd z
    ((finCongr (profileLen_regProfile k lam)).permCongr (stableLift x.1)) h2
  rwa [thetaProj_permCongr, thetaProj_permCongr] at hproj

/-- Up-to-$t$ wrapper of `interleaveReg_thetaProj_pid_mem`. -/
theorem interleaveReg_thetaProj_pid_mem_of_le {k s lam t : ℕ}
    {z : Fin (s * lam) → Fin (k * lam + 1)} (hz : z ∈ regOuterDomain (k * lam) s lam)
    (x : RegMultiPerm k lam) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t (interleaveReg z x).1) :
    thetaProj (k * lam) y.stdPerm ∈ projectedOuterSet (k * lam) (s * lam) t z := by
  obtain ⟨d, hd, hyd⟩ := mem_mpPIDDescendantsLe_iff.mp hy
  exact interleaveReg_thetaProj_pid_mem hd hz x hyd

/-- **Regular Outer Projection under SID** (`mp:eq:regular-outer-projection`):
if $z \in \mathcal{Z}^{\mathrm{reg}}_{k\lambda, s\lambda, \lambda}$ and $y$ is obtained from
$\mathrm{Int}^{\mathrm{reg}}_z(x)$ after $d \le t$ SIDs, then
$\Theta_{k\lambda}(\mathrm{Lift}(y)) \in \mathcal{T}_{\le t}(z)$. -/
theorem interleaveReg_thetaProj_sid_mem {k s lam t d : ℕ} (hd : d ≤ t)
    {z : Fin (s * lam) → Fin (k * lam + 1)} (hz : z ∈ regOuterDomain (k * lam) s lam)
    (x : RegMultiPerm k lam) {y : List (Fin (k + s))}
    (hy : y ∈ mpSIDDescendantsExact d (interleaveReg z x).1) :
    thetaProj (k * lam) y.stdPerm ∈ projectedOuterSet (k * lam) (s * lam) t z := by
  obtain ⟨I, hI, rfl⟩ := mem_mpSIDDescendantsExact_iff.mp hy
  set u := (interleaveReg z x).1
  have hpid : mpDelPID I u ∈ mpPIDDescendantsExact d u :=
    mem_mpPIDDescendantsExact_iff.mpr ⟨I, hI, rfl⟩
  have hstd_eq : std (delSID I u) = std (mstd (delSID I u)) :=
    eq_stableLift_of_lt_iff (mstd (delSID I u)) fun i j ↦ by
      rw [std_lt_iff, mstd_lt_iff, mstd_eq_iff]
  have hs : (finCongr (List.length_ofFn (f := delSID I u))).permCongr (mpDelSID I u).stdPerm =
      (finCongr (List.length_ofFn (f := mstd (delSID I u)))).permCongr (mpDelPID I u).stdPerm := by
    simpa [mpDelSID_def, delSIDList_def, mpDelPID_def, ← std_def] using hstd_eq
  have hproj_eq : thetaProj (k * lam) (mpDelSID I u).stdPerm =
      thetaProj (k * lam) (mpDelPID I u).stdPerm :=
    (thetaProj_permCongr (k * lam) (List.length_ofFn (f := delSID I u))
      (mpDelSID I u).stdPerm).symm.trans
      ((congrArg (thetaProj (k * lam)) hs).trans
        (thetaProj_permCongr (k * lam) (List.length_ofFn (f := mstd (delSID I u)))
          (mpDelPID I u).stdPerm))
  rw [hproj_eq]
  exact interleaveReg_thetaProj_pid_mem hd hz x hpid

/-- Up-to-$t$ wrapper of `interleaveReg_thetaProj_sid_mem`. -/
theorem interleaveReg_thetaProj_sid_mem_of_le {k s lam t : ℕ}
    {z : Fin (s * lam) → Fin (k * lam + 1)} (hz : z ∈ regOuterDomain (k * lam) s lam)
    (x : RegMultiPerm k lam) {y : List (Fin (k + s))}
    (hy : y ∈ mpSIDDescendantsLe t (interleaveReg z x).1) :
    thetaProj (k * lam) y.stdPerm ∈ projectedOuterSet (k * lam) (s * lam) t z := by
  obtain ⟨d, hd, hyd⟩ := mem_mpSIDDescendantsLe_iff.mp hy
  exact interleaveReg_thetaProj_sid_mem hd hz x hyd

/-- Unique outer dictionary recovery under PIDs on `regOuterCodeClass`
(`mp:lem:regular-outer-realization`). -/
theorem outerDictLookup_regPID_eq_some {k s lam t : ℕ} (hr : 2 * t ≤ s * lam)
    {z : Fin (s * lam) → Fin (k * lam + 1)} (hz : z ∈ regOuterCodeClass (k * lam) s lam t)
    (x : RegMultiPerm k lam) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t (interleaveReg z x).1) :
    outerDictLookup t (regOuterCodeClass (k * lam) s lam t)
      (thetaProj (k * lam) y.stdPerm) = some z :=
  outerDictLookup_eq_some (regOuterCodeClass_disjoint hr) hz
    (interleaveReg_thetaProj_pid_mem_of_le (regOuterCodeClass_subset _ _ _ _ hz) x hy)

/-- Unique outer dictionary recovery under SIDs on `regOuterCodeClass`
(`mp:lem:regular-outer-realization`). -/
theorem outerDictLookup_regSID_eq_some {k s lam t : ℕ} (hr : 2 * t ≤ s * lam)
    {z : Fin (s * lam) → Fin (k * lam + 1)} (hz : z ∈ regOuterCodeClass (k * lam) s lam t)
    (x : RegMultiPerm k lam) {y : List (Fin (k + s))}
    (hy : y ∈ mpSIDDescendantsLe t (interleaveReg z x).1) :
    outerDictLookup t (regOuterCodeClass (k * lam) s lam t)
      (thetaProj (k * lam) y.stdPerm) = some z :=
  outerDictLookup_eq_some (regOuterCodeClass_disjoint hr) hz
    (interleaveReg_thetaProj_sid_mem_of_le (regOuterCodeClass_subset _ _ _ _ hz) x hy)

end Papers.arxiv_2609_37578
