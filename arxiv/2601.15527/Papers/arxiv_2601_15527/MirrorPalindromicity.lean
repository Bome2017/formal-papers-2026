module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Palindromicity
   of multivariate Eulerian polynomials", arXiv:2601.15527, https://arxiv.org/abs/2601.15527.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_15527/README.md.
-/

public import Papers.arxiv_2601_15527.DescentCounting

/-!
# Multivariate Eulerian Mirrorpalindromicity

Formalizes Section 6 of Alejandro González Nevado, *Palindromicity of multivariate Eulerian
polynomials* (`arXiv:2601.15527v1`, `main.tex`, lines 318–337),
proving under standard Lean axioms that the $n$-th multivariate Eulerian polynomial is
mirrorpalindromic via a four-step cyclic-cut bijection
$R(n, [2, n + 1] \setminus K) \simeq R(n, \tau_n(K))$.

## Main declarations

- `Papers.arxiv_2601_15527.liftFixLastEquiv`,
  `Papers.arxiv_2601_15527.apply_last_eq_last_of_notMem_descentTopNatSet`, `step1LiftEquiv`.
- `Papers.arxiv_2601_15527.cutRotateToZeroLast`, `cutRotateFromZeroLast`, `cutThroughOneEquiv`,
  `descentTopNatSet_cutThroughOneEquiv`, `conditionedPerms_exactDescentSet_ne`, `step2CutEquiv`.
- `Papers.arxiv_2601_15527.tauValueRevEquiv`, `step3TauEquiv`, `exactDescentMirrorEquiv`,
  `card_exactDescentSet_sdiff_eq_tauSet`.
- `Papers.arxiv_2601_15527.cofactorExponent_activeEulerianPoly`,
  `isMirrorPalindromic_activeEulerianPoly`, `isMirrorPalindromic_activeEulerianPoly_real`,
  `activeMirrorPerm`, `mvReciprocal_multivariateEulerianPoly_eq_rename`.

## Source correspondence

- `main.tex:322-324` (Active-variable convention): `activeToNatEmb`, `activeMirrorPerm`.
- `main.tex:328-334`, `\label{especialita}` (Theorem 6.2 and four-step bijective proof):
  `step1LiftEquiv`, `cutThroughOneEquiv`, `ascentCut_mem_exactDescentSet_and_apply_last_ne_zero`,
  `conditionedPerms_exactDescentSet_ne`, `step2CutEquiv`, `step3TauEquiv`,
  `exactDescentMirrorEquiv`, `isMirrorPalindromic_activeEulerianPoly`,
  `mvReciprocal_multivariateEulerianPoly_eq_rename`.
-/

public section

namespace Papers.arxiv_2601_15527

open Polynomial MvPolynomial Equiv

/-! ### Descent-top-preserving lifting -/

private def unliftFun {n : ℕ} (π : Perm (Fin (n + 2)))
    (hπ : π (Fin.last (n + 1)) = Fin.last (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(π i.castSucc).val, by
    by_contra hge
    have heq : π i.castSucc = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    exact (Fin.castSucc_lt_last i).ne (π.injective (heq.trans hπ.symm))⟩

private def unliftFixLast {n : ℕ} (π : Perm (Fin (n + 2)))
    (hπ : π (Fin.last (n + 1)) = Fin.last (n + 1)) : Perm (Fin (n + 1)) where
  toFun := unliftFun π hπ
  invFun := unliftFun π.symm (π.symm_apply_eq.mpr hπ.symm)
  left_inv i := Fin.ext <| by
    change (π.symm (unliftFun π hπ i).castSucc).val = i.val
    rw [show (unliftFun π hπ i).castSucc = π i.castSucc from Fin.ext rfl, π.symm_apply_apply]; rfl
  right_inv i := Fin.ext <| by
    change (π (unliftFun π.symm (π.symm_apply_eq.mpr hπ.symm) i).castSucc).val = i.val
    rw [show (unliftFun π.symm _ i).castSucc = π.symm i.castSucc from Fin.ext rfl,
      π.apply_symm_apply]; rfl

private lemma liftFixLast_unliftFixLast {n : ℕ} (π : Perm (Fin (n + 2)))
    (hπ : π (Fin.last (n + 1)) = Fin.last (n + 1)) :
    liftFixLast (unliftFixLast π hπ) = π := by
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp [hπ, unliftFixLast, unliftFun]

/-- Bijection $\mathfrak{S}_{n+1} \xrightarrow{\sim} \mathfrak{S}_{n+2}^{n+2 \to n+2}$. -/
def liftFixLastEquiv (n : ℕ) :
    Perm (Fin (n + 1)) ≃
      {π : Perm (Fin (n + 2)) // π (Fin.last (n + 1)) = Fin.last (n + 1)} where
  toFun σ := ⟨liftFixLast σ, liftFixLast_last σ⟩
  invFun π := unliftFixLast π.1 π.2
  left_inv σ := by ext i; simp [unliftFixLast, unliftFun]
  right_inv π := Subtype.ext (liftFixLast_unliftFixLast π.1 π.2)

@[simp] theorem liftFixLastEquiv_apply_coe {n : ℕ} (σ : Perm (Fin (n + 1))) :
    ((liftFixLastEquiv n σ) : Perm (Fin (n + 2))) = liftFixLast σ := by rfl

@[simp] theorem liftFixLast_liftFixLastEquiv_symm {n : ℕ}
    (π : {π : Perm (Fin (n + 2)) // π (Fin.last (n + 1)) = Fin.last (n + 1)}) :
    liftFixLast ((liftFixLastEquiv n).symm π) = π.1 := liftFixLast_unliftFixLast π.1 π.2

/-- `Fin.last (n + 1)` belongs to `π.descentTopSet` iff `π` does not fix `Fin.last (n + 1)`. -/
theorem last_mem_descentTopSet_iff {n : ℕ} (π : Perm (Fin (n + 2))) :
    Fin.last (n + 1) ∈ π.descentTopSet ↔ π (Fin.last (n + 1)) ≠ Fin.last (n + 1) := by
  rw [Perm.mem_descentTopSet_iff]; refine ⟨fun ⟨i, hi, hval, _⟩ hfix ↦ ?_, fun hne ↦ ?_⟩
  · have hil := π.injective (hval.trans hfix.symm); rw [hil, Fin.val_last] at hi; omega
  · let k := π.symm (Fin.last (n + 1))
    have hπk : π k = Fin.last (n + 1) := π.apply_symm_apply _
    have hklt : k.val < n + 1 := lt_of_le_of_ne (Fin.le_last k)
      (Fin.val_ne_of_ne fun (hk : k = Fin.last (n + 1)) ↦ hne (hk ▸ hπk))
    have hk1 : k.val + 1 < n + 2 := by omega
    have hidx : (⟨k.val + 1, hk1⟩ : Fin (n + 2)) ≠ k :=
      fun heq ↦ by have hv := congr_arg Fin.val heq; simp only at hv; omega
    exact ⟨k, hk1, hπk, hπk ▸ lt_of_le_of_ne (Fin.le_last _)
      fun heq ↦ hidx (π.injective (heq.trans hπk.symm))⟩

private lemma succ_succ_mem_descentTopNatSet_iff {n : ℕ} (π : Perm (Fin (n + 2))) :
    n + 2 ∈ descentTopNatSet π ↔ π (Fin.last (n + 1)) ≠ Fin.last (n + 1) := by
  rw [← last_mem_descentTopSet_iff, descentTopNatSet_def]
  simpa using Finset.mem_map' (shiftOneEmb (n + 2)) (a := Fin.last (n + 1)) (s := π.descentTopSet)

/-- Any $\pi \in \mathfrak{S}_{n+2}$ whose $\mathcal{DT}(\pi)$ omits $n + 2$ fixes `Fin.last`. -/
theorem apply_last_eq_last_of_notMem_descentTopNatSet {n : ℕ} (π : Perm (Fin (n + 2)))
    (h : n + 2 ∉ descentTopNatSet π) : π (Fin.last (n + 1)) = Fin.last (n + 1) :=
  not_ne_iff.mp (h ∘ (succ_succ_mem_descentTopNatSet_iff π).mpr)

/-- For $L \subseteq [2, n + 1]$, $R(n + 1, L) \subseteq \mathfrak{S}_{n+2}^{n+2 \to n+2}$. -/
theorem exactDescentSet_succ_subset_conditionedPerms (n : ℕ) {L : Finset ℕ}
    (hL : L ⊆ Finset.Icc 2 (n + 1)) :
    exactDescentSet (n + 1) L ⊆
      conditionedPerms Finset.univ (Fin.last (n + 1)) (Fin.last (n + 1)) := fun π hπ ↦
  (mem_conditionedPerms_iff _ _ _ _).mpr ⟨Finset.mem_univ π,
    apply_last_eq_last_of_notMem_descentTopNatSet π <| fun hm ↦ by
      rw [(mem_exactDescentSet_iff _ _ _).mp hπ] at hm
      have hb := Finset.mem_Icc.mp (hL hm); omega⟩

/-- Lifting bijection $R(n, L) \xrightarrow{\sim} R(n + 1, L)$ for $L \subseteq [2, n + 1]$. -/
def step1LiftEquiv (n : ℕ) {L : Finset ℕ} (hL : L ⊆ Finset.Icc 2 (n + 1)) :
    {σ // σ ∈ exactDescentSet n L} ≃ {π // π ∈ exactDescentSet (n + 1) L} where
  toFun σ := ⟨liftFixLast σ.1, by
    rw [mem_exactDescentSet_iff, descentTopNatSet_liftFixLast]
    exact (mem_exactDescentSet_iff n L σ.1).mp σ.2⟩
  invFun π := ⟨(liftFixLastEquiv n).symm ⟨π.1, ((mem_conditionedPerms_iff _ _ _ _).mp
      (exactDescentSet_succ_subset_conditionedPerms n hL π.2)).2⟩, by
    rw [mem_exactDescentSet_iff, ← descentTopNatSet_liftFixLast, liftFixLast_liftFixLastEquiv_symm]
    exact (mem_exactDescentSet_iff (n + 1) L π.1).mp π.2⟩
  left_inv σ := Subtype.ext ((liftFixLastEquiv n).left_inv σ.1)
  right_inv π := Subtype.ext (liftFixLast_liftFixLastEquiv_symm _)

/-! ### Cut-through-$1$ cyclic rotation -/

private lemma val_one_fin_succ_succ (n : ℕ) : (1 : Fin (n + 2)).val = 1 :=
  Nat.mod_eq_of_lt (Nat.one_lt_succ_succ n)
private lemma last_add_one_eq_zero (n : ℕ) : (Fin.last (n + 1) : Fin (n + 2)) + 1 = 0 := by
  ext; simp [Fin.add_def]
private lemma last_add_add_one {n : ℕ} (x : Fin (n + 2)) :
    (Fin.last (n + 1) : Fin (n + 2)) + (x + 1) = x := by
  calc (Fin.last (n + 1) : Fin (n + 2)) + (x + 1)
      = ((Fin.last (n + 1) : Fin (n + 2)) + 1) + x := by abel
    _ = x := by rw [last_add_one_eq_zero, zero_add]
private lemma add_one_eq_mk_of_ne_last {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1)) :
    ∃ h : i.val + 1 < n + 2, i + 1 = ⟨i.val + 1, h⟩ := by
  have hilt : i.val < n + 1 := lt_of_le_of_ne (Fin.le_last i) (Fin.val_ne_of_ne hi)
  refine ⟨by omega, Fin.ext ?_⟩
  simp only [Fin.add_def, val_one_fin_succ_succ]; exact Nat.mod_eq_of_lt (by omega)

/-- Cyclic rotation cutting $\pi \in \mathfrak{S}_{n+2}$ after `0` ($1$ in $1$-based notation). -/
def cutRotateToZeroLast {n : ℕ} (π : Perm (Fin (n + 2))) : Perm (Fin (n + 2)) :=
  (Equiv.addRight (π.symm 0 + 1)).trans π
theorem cutRotateToZeroLast_def {n : ℕ} (π : Perm (Fin (n + 2))) :
    cutRotateToZeroLast π = (Equiv.addRight (π.symm 0 + 1)).trans π := by rfl
@[simp] theorem cutRotateToZeroLast_apply {n : ℕ} (π : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    cutRotateToZeroLast π i = π (i + (π.symm 0 + 1)) := by rfl
theorem cutRotateToZeroLast_last {n : ℕ} (π : Perm (Fin (n + 2))) :
    cutRotateToZeroLast π (Fin.last (n + 1)) = 0 := by
  rw [cutRotateToZeroLast_apply, last_add_add_one, π.apply_symm_apply]

/-- Inverse cyclic rotation cutting $\mu \in \mathfrak{S}_{n+2}$ after `Fin.last (n + 1)`. -/
def cutRotateFromZeroLast {n : ℕ} (μ : Perm (Fin (n + 2))) : Perm (Fin (n + 2)) :=
  (Equiv.addRight (μ.symm (Fin.last (n + 1)) + 1)).trans μ
theorem cutRotateFromZeroLast_def {n : ℕ} (μ : Perm (Fin (n + 2))) :
    cutRotateFromZeroLast μ = (Equiv.addRight (μ.symm (Fin.last (n + 1)) + 1)).trans μ := by rfl
@[simp] theorem cutRotateFromZeroLast_apply {n : ℕ} (μ : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    cutRotateFromZeroLast μ i = μ (i + (μ.symm (Fin.last (n + 1)) + 1)) := by rfl
theorem cutRotateFromZeroLast_last {n : ℕ} (μ : Perm (Fin (n + 2))) :
    cutRotateFromZeroLast μ (Fin.last (n + 1)) = Fin.last (n + 1) := by
  rw [cutRotateFromZeroLast_apply, last_add_add_one, μ.apply_symm_apply]

private lemma cutRotate_inv {n : ℕ} (a b : Fin (n + 2)) (ρ : Perm (Fin (n + 2)))
    (hρ : ρ (Fin.last (n + 1)) = b) :
    let μ : Perm (Fin (n + 2)) := (Equiv.addRight (ρ.symm a + 1)).trans ρ
    ((Equiv.addRight (μ.symm b + 1)).trans μ : Perm (Fin (n + 2))) = ρ := by
  intro μ; refine Perm.ext fun i ↦ ?_
  let c := ρ.symm a + 1
  have hsymm : μ.symm b = Fin.last (n + 1) - c :=
    μ.symm_apply_eq.mpr (by change b = ρ (Fin.last (n + 1) - c + c); simp [hρ])
  have hshift : μ.symm b + 1 = -c := by
    rw [hsymm]
    calc Fin.last (n + 1) - c + 1 = (Fin.last (n + 1) + 1) - c := by abel
      _ = -c := by rw [last_add_one_eq_zero, zero_sub]
  change ρ (i + (μ.symm b + 1) + c) = ρ i; rw [hshift]; simp

/-- Bijection $\mathfrak{S}_{n+2}^{n+2 \to n+2} \xrightarrow{\sim}
\mathfrak{S}_{n+2}^{n+2 \to 1}$ defined by cutting through $1$ (`0 : Fin (n + 2)`). -/
def cutThroughOneEquiv (n : ℕ) :
    {π : Perm (Fin (n + 2)) // π (Fin.last (n + 1)) = Fin.last (n + 1)} ≃
      {μ : Perm (Fin (n + 2)) // μ (Fin.last (n + 1)) = 0} where
  toFun π := ⟨cutRotateToZeroLast π.1, cutRotateToZeroLast_last π.1⟩
  invFun μ := ⟨cutRotateFromZeroLast μ.1, cutRotateFromZeroLast_last μ.1⟩
  left_inv π := Subtype.ext (cutRotate_inv 0 (Fin.last (n + 1)) π.1 π.2)
  right_inv μ := Subtype.ext (cutRotate_inv (Fin.last (n + 1)) 0 μ.1 μ.2)

@[simp] theorem cutThroughOneEquiv_apply_coe {n : ℕ}
    (π : {π : Perm (Fin (n + 2)) // π (Fin.last (n + 1)) = Fin.last (n + 1)}) :
    ((cutThroughOneEquiv n π) : Perm (Fin (n + 2))) = cutRotateToZeroLast π.1 := by rfl
@[simp] theorem cutThroughOneEquiv_symm_apply_coe {n : ℕ}
    (μ : {μ : Perm (Fin (n + 2)) // μ (Fin.last (n + 1)) = 0}) :
    (((cutThroughOneEquiv n).symm μ) : Perm (Fin (n + 2))) = cutRotateFromZeroLast μ.1 := by rfl

private def cyclicDescentTopSet {n : ℕ} (ρ : Perm (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun v ↦ ρ (ρ.symm v + 1) < v

private lemma cyclicDescentTopSet_addRight_trans {n : ℕ} (c : Fin (n + 2))
    (ρ : Perm (Fin (n + 2))) :
    cyclicDescentTopSet ((Equiv.addRight c).trans ρ) = cyclicDescentTopSet ρ := by
  ext v; simp only [cyclicDescentTopSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have harg : ((Equiv.addRight c).trans ρ) (((Equiv.addRight c).trans ρ).symm v + 1) =
      ρ (ρ.symm v + 1) := by
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.addRight_symm]
    congr 1; exact show (ρ.symm v + -c) + 1 + c = ρ.symm v + 1 by abel
  rw [harg]

private lemma mem_descentTopSet_iff_symm_add_one {n : ℕ} (ρ : Perm (Fin (n + 2)))
    (v : Fin (n + 2)) :
    v ∈ ρ.descentTopSet ↔ ρ.symm v ≠ Fin.last (n + 1) ∧ ρ (ρ.symm v + 1) < v := by
  rw [Perm.mem_descentTopSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl, hlt⟩; rw [ρ.symm_apply_apply]
    have hne : i ≠ Fin.last (n + 1) := fun heq ↦ by rw [heq, Fin.val_last] at hi; omega
    obtain ⟨_, hadd⟩ := add_one_eq_mk_of_ne_last hne; exact ⟨hne, hadd.symm ▸ hlt⟩
  · rintro ⟨hne, hlt⟩; obtain ⟨hi, hadd⟩ := add_one_eq_mk_of_ne_last hne
    exact ⟨ρ.symm v, hi, ρ.apply_symm_apply v, by rw [← hadd, ρ.apply_symm_apply]; exact hlt⟩

private lemma cyclicDescentTopSet_eq {n : ℕ} (ρ : Perm (Fin (n + 2))) :
    cyclicDescentTopSet ρ =
      if ρ 0 < ρ (Fin.last (n + 1)) then insert (ρ (Fin.last (n + 1))) ρ.descentTopSet
      else ρ.descentTopSet := by
  split_ifs with hlt <;> ext v <;>
    simp only [cyclicDescentTopSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, mem_descentTopSet_iff_symm_add_one]
  · by_cases hv : v = ρ (Fin.last (n + 1))
    · subst hv; rw [ρ.symm_apply_apply, last_add_one_eq_zero]; simp [hlt]
    · simp [hv, show ρ.symm v ≠ Fin.last (n + 1) from fun h ↦ hv (by rw [← h, ρ.apply_symm_apply])]
  · by_cases hsymm : ρ.symm v = Fin.last (n + 1)
    · have hv : v = ρ (Fin.last (n + 1)) := by rw [← hsymm, ρ.apply_symm_apply]
      subst hv; rw [hsymm, last_add_one_eq_zero]; exact iff_of_false hlt (fun h ↦ h.1 rfl)
    · exact (and_iff_right hsymm).symm

/-- Cutting $\pi \in \mathfrak{S}_{n+2}^{n+2 \to n+2}$ through $1$ adds `Fin.last (n + 1)` to
`descentTopSet`. -/
theorem descentTopSet_cutThroughOneEquiv {n : ℕ}
    (π : {π : Perm (Fin (n + 2)) // π (Fin.last (n + 1)) = Fin.last (n + 1)}) :
    ((cutThroughOneEquiv n π) : Perm (Fin (n + 2))).descentTopSet =
      insert (Fin.last (n + 1)) π.1.descentTopSet := by
  let μ : Perm (Fin (n + 2)) := cutThroughOneEquiv n π
  have hμ : cyclicDescentTopSet μ = μ.descentTopSet := by
    rw [cyclicDescentTopSet_eq μ, (cutThroughOneEquiv n π).2]; simp
  have hπ0 : π.1 0 < π.1 (Fin.last (n + 1)) := by
    rw [π.2]
    have h0ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) :=
      fun heq ↦ by have hv := congr_arg Fin.val heq; simp at hv
    exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦ h0ne (π.1.injective (heq.trans π.2.symm))
  rw [← hμ, show μ = (Equiv.addRight (π.1.symm 0 + 1)).trans π.1 from rfl,
    cyclicDescentTopSet_addRight_trans, cyclicDescentTopSet_eq π.1,
    ite_eq_left_iff.mpr fun h ↦ absurd hπ0 h, π.2]

/-- Cutting $\pi \in \mathfrak{S}_{n+2}^{n+2 \to n+2}$ through $1$ adds $n + 2$ to
$\mathcal{DT}$. -/
theorem descentTopNatSet_cutThroughOneEquiv {n : ℕ}
    (π : {π : Perm (Fin (n + 2)) // π (Fin.last (n + 1)) = Fin.last (n + 1)}) :
    descentTopNatSet ((cutThroughOneEquiv n π) : Perm (Fin (n + 2))) =
      insert (n + 2) (descentTopNatSet π.1) := by
  rw [descentTopNatSet_def, descentTopNatSet_def, descentTopSet_cutThroughOneEquiv,
    Finset.map_insert]; simp

/-- Cutting $\mu \in R(n + 1, S) \cap \mathfrak{S}_{n+2}^{n+2 \to 1}$ through an ascent
$\mu(i) < \mu(i + 1)$ yields a permutation in $R(n + 1, S)$ outside
$\mathfrak{S}_{n+2}^{n+2 \to 1}$. -/
theorem ascentCut_mem_exactDescentSet_and_apply_last_ne_zero {n : ℕ} {S : Finset ℕ}
    {μ : Perm (Fin (n + 2))} (hμ : μ ∈ conditionedPerms (exactDescentSet (n + 1) S)
      (Fin.last (n + 1)) 0)
    {i : Fin (n + 2)} (hi : i.val + 1 < n + 2) (hasc : μ i < μ ⟨i.val + 1, hi⟩) :
    ((Equiv.addRight (i + 1)).trans μ : Perm (Fin (n + 2))) ∈ exactDescentSet (n + 1) S ∧
      ((Equiv.addRight (i + 1)).trans μ : Perm (Fin (n + 2))) (Fin.last (n + 1)) ≠ 0 := by
  obtain ⟨hmem, hlast0⟩ := (mem_conditionedPerms_iff _ _ _ _).mp hμ
  rw [mem_exactDescentSet_iff] at hmem ⊢
  let μ' : Perm (Fin (n + 2)) := (Equiv.addRight (i + 1)).trans μ
  have hlast_apply : μ' (Fin.last (n + 1)) = μ i := by
    change μ (Fin.last (n + 1) + (i + 1)) = μ i; rw [last_add_add_one]
  have hine : i ≠ Fin.last (n + 1) := fun heq ↦ by rw [heq, Fin.val_last] at hi; omega
  refine ⟨?_, hlast_apply ▸ fun heq ↦ hine (μ.injective (heq.trans hlast0.symm))⟩
  obtain ⟨_, hadd⟩ := add_one_eq_mk_of_ne_last hine
  have hμ'0 : μ' 0 = μ ⟨i.val + 1, hi⟩ := by
    change μ (0 + (i + 1)) = μ ⟨i.val + 1, hi⟩; rw [zero_add, hadd]
  have hdt' : cyclicDescentTopSet μ' = μ'.descentTopSet := by
    rw [cyclicDescentTopSet_eq μ', hμ'0, hlast_apply]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hasc (not_lt_of_ge hlt.le)
  have hdt0 : cyclicDescentTopSet μ = μ.descentTopSet := by
    rw [cyclicDescentTopSet_eq μ, hlast0]; simp
  rw [descentTopNatSet_def, ← hdt', cyclicDescentTopSet_addRight_trans (i + 1) μ, hdt0,
    ← descentTopNatSet_def, hmem]

/-- Witness that $R(n + 1, L \cup \{n + 2\}) \cap \mathfrak{S}_{n+2}^{n+2 \to 1} \neq
R(n + 1, L \cup \{n + 2\})$ for $n = 1, L = \emptyset$. -/
theorem conditionedPerms_exactDescentSet_ne :
    conditionedPerms (exactDescentSet 2 {3}) (Fin.last 2) 0 ≠ exactDescentSet 2 {3} := by
  let π : Perm (Fin 3) := liftFixLast (1 : Perm (Fin 2))
  let μ : Perm (Fin 3) := cutRotateToZeroLast π
  have hπdt : descentTopNatSet π = ∅ := by
    rw [descentTopNatSet_liftFixLast, descentTopNatSet_def, Finset.map_eq_empty]
    ext v; rw [Perm.mem_descentTopSet_iff]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨i, hi, _, hlt⟩; simp only [Perm.one_apply, Fin.lt_def] at hlt; omega
  have hμmem : μ ∈ conditionedPerms (exactDescentSet 2 {3}) (Fin.last 2) 0 := by
    rw [mem_conditionedPerms_iff, mem_exactDescentSet_iff]
    simpa [μ, hπdt] using And.intro (descentTopNatSet_cutThroughOneEquiv ⟨π, liftFixLast_last 1⟩)
      (cutRotateToZeroLast_last π)
  have hπ0 : π.symm 0 = 0 :=
    π.symm_apply_eq.mpr (liftFixLast_castSucc (1 : Perm (Fin 2)) (0 : Fin 2)).symm
  have hasc : μ (0 : Fin 3) < μ (1 : Fin 3) := by
    have h0 : μ 0 = 1 := by
      simpa [μ, cutRotateToZeroLast_apply, hπ0] using liftFixLast_castSucc (1 : Perm (Fin 2)) 1
    have h1 : μ 1 = 2 := by
      have hidx : (1 : Fin 3) + 1 = Fin.last 2 := by decide
      simpa [μ, cutRotateToZeroLast_apply, hπ0, hidx] using liftFixLast_last (1 : Perm (Fin 2))
    rw [h0, h1]; decide
  obtain ⟨hmem', hne0⟩ := ascentCut_mem_exactDescentSet_and_apply_last_ne_zero hμmem
    (i := (0 : Fin 3)) (by decide) hasc
  exact fun heq ↦ hne0 (((mem_conditionedPerms_iff _ _ _ _).mp (heq ▸ hmem')).2)

private def cutExactDescentEquiv (n : ℕ) {L : Finset ℕ} (hL : L ⊆ Finset.Icc 2 (n + 1)) :
    {π // π ∈ exactDescentSet (n + 1) L} ≃
      {μ // μ ∈ conditionedPerms (exactDescentSet (n + 1) (insert (n + 2) L))
        (Fin.last (n + 1)) 0} where
  toFun π := ⟨cutRotateToZeroLast π.1, by
    have hπlast := ((mem_conditionedPerms_iff _ _ _ _).mp
      (exactDescentSet_succ_subset_conditionedPerms n hL π.2)).2
    rw [mem_conditionedPerms_iff, mem_exactDescentSet_iff,
      ← cutThroughOneEquiv_apply_coe ⟨π.1, hπlast⟩, descentTopNatSet_cutThroughOneEquiv,
      (mem_exactDescentSet_iff (n + 1) L π.1).mp π.2]
    exact ⟨rfl, cutRotateToZeroLast_last π.1⟩⟩
  invFun μ := ⟨cutRotateFromZeroLast μ.1, by
    have hμcond := (mem_conditionedPerms_iff _ _ _ _).mp μ.2
    let π := (cutThroughOneEquiv n).symm ⟨μ.1, hμcond.2⟩
    rw [mem_exactDescentSet_iff, ← cutThroughOneEquiv_symm_apply_coe ⟨μ.1, hμcond.2⟩]
    have hins : insert (n + 2) (descentTopNatSet π.1) = insert (n + 2) L := by
      rw [← descentTopNatSet_cutThroughOneEquiv π, Equiv.apply_symm_apply]
      exact (mem_exactDescentSet_iff (n + 1) _ μ.1).mp hμcond.1
    have herase := congr_arg (fun s : Finset ℕ ↦ s.erase (n + 2)) hins
    rwa [Finset.erase_insert (fun hm ↦ (succ_succ_mem_descentTopNatSet_iff π.1).mp hm π.2),
      Finset.erase_insert (fun hm ↦ by have hb := Finset.mem_Icc.mp (hL hm); omega)] at herase⟩
  left_inv π := Subtype.ext <| congr_arg
    (Subtype.val : {ρ : Perm (Fin (n + 2)) // ρ (Fin.last (n + 1)) = Fin.last (n + 1)} → _)
    ((cutThroughOneEquiv n).left_inv ⟨π.1, ((mem_conditionedPerms_iff _ _ _ _).mp
      (exactDescentSet_succ_subset_conditionedPerms n hL π.2)).2⟩)
  right_inv μ := Subtype.ext <| congr_arg
    (Subtype.val : {ρ : Perm (Fin (n + 2)) // ρ (Fin.last (n + 1)) = 0} → _)
    ((cutThroughOneEquiv n).right_inv ⟨μ.1, ((mem_conditionedPerms_iff _ _ _ _).mp μ.2).2⟩)

/-- Bijection $R(n, L) \xrightarrow{\sim} R(n + 1, L \cup \{n + 2\}) \cap
\mathfrak{S}_{n+2}^{n+2 \to 1}$ for $L \subseteq [2, n + 1]$. -/
def step2CutEquiv (n : ℕ) {L : Finset ℕ} (hL : L ⊆ Finset.Icc 2 (n + 1)) :
    {σ // σ ∈ exactDescentSet n L} ≃
      {μ // μ ∈ conditionedPerms (exactDescentSet (n + 1) (insert (n + 2) L))
        (Fin.last (n + 1)) 0} :=
  (step1LiftEquiv n hL).trans (cutExactDescentEquiv n hL)

/-! ### Value-reversal by $\tau$ and unlifting -/

/-- Under `shiftOneEmb (n + 2)`, `Fin.rev` corresponds to $\tau_n(i) = n + 3 - i$. -/
theorem shiftOneEmb_rev (n : ℕ) (i : Fin (n + 2)) :
    shiftOneEmb (n + 2) i.rev = tauMap n (shiftOneEmb (n + 2) i) := by
  simp only [shiftOneEmb_apply, tauMap_apply, Fin.val_rev]; omega

/-- $\tau_s$ maps $[2, s + 1]$ into $[2, s + 1]$. -/
theorem tauMap_mem_Icc {s i : ℕ} (hi : i ∈ Finset.Icc 2 (s + 1)) :
    tauMap s i ∈ Finset.Icc 2 (s + 1) := by
  rw [Finset.mem_Icc] at hi ⊢; simp only [tauMap_apply]; omega

/-- $\tau_s$ preserves subsets of $[2, s + 1]$. -/
theorem tauSet_subset_Icc {s : ℕ} {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (s + 1)) :
    tauSet s K ⊆ Finset.Icc 2 (s + 1) := fun x hx ↦ by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (tauSet_def s K ▸ hx); exact tauMap_mem_Icc (hK hy)

/-- Membership in $\tau_s(K)$ for $K \subseteq [2, s + 1]$ and $x \in [2, s + 1]$. -/
theorem mem_tauSet_iff_of_subset_Icc {s : ℕ} {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (s + 1)) {x : ℕ} (hx : x ∈ Finset.Icc 2 (s + 1)) :
    x ∈ tauSet s K ↔ tauMap s x ∈ K := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (tauSet_def s K ▸ hmem)
    have hyb := Finset.mem_Icc.mp (hK hy); convert hy using 1; simp only [tauMap_apply]; omega
  · have hxb := Finset.mem_Icc.mp hx
    exact tauSet_def s K ▸ Finset.mem_image.mpr ⟨tauMap s x, hmem, by
      simp only [tauMap_apply]; omega⟩

/-- $\tau_s(\tau_s(K)) = K$ for $K \subseteq [2, s + 1]$. -/
theorem tauSet_tauSet {s : ℕ} {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (s + 1)) :
    tauSet s (tauSet s K) = K := by
  ext x; by_cases hx : x ∈ Finset.Icc 2 (s + 1)
  · have hxb := Finset.mem_Icc.mp hx
    rw [mem_tauSet_iff_of_subset_Icc (tauSet_subset_Icc hK) hx,
      mem_tauSet_iff_of_subset_Icc hK (tauMap_mem_Icc hx)]
    convert Iff.rfl using 2; simp only [tauMap_apply]; omega
  · exact iff_of_false (fun h ↦ hx (tauSet_subset_Icc (tauSet_subset_Icc hK) h))
      (fun h ↦ hx (hK h))

/-- Value-reversal bijection $\mathfrak{S}_{n+2}^{n+2 \to 1} \xrightarrow{\sim}
\mathfrak{S}_{n+2}^{n+2 \to n+2}$ given by left-multiplying by `Fin.revPerm`. -/
def tauValueRevEquiv (n : ℕ) :
    {μ : Perm (Fin (n + 2)) // μ (Fin.last (n + 1)) = 0} ≃
      {ν : Perm (Fin (n + 2)) // ν (Fin.last (n + 1)) = Fin.last (n + 1)} where
  toFun μ := ⟨(Fin.revPerm : Perm (Fin (n + 2))) * μ.1, by simp [Perm.mul_apply, μ.2]⟩
  invFun ν := ⟨(Fin.revPerm : Perm (Fin (n + 2))) * ν.1, by simp [Perm.mul_apply, ν.2]⟩
  left_inv μ := by ext i; simp [Perm.mul_apply]
  right_inv ν := by ext i; simp [Perm.mul_apply]

/-- Characterization of `((Fin.revPerm : Perm (Fin (n + 2))) * μ).descentTopSet` when
`μ (Fin.last (n + 1)) = 0`. -/
theorem mem_descentTopSet_revPerm_mul_iff {n : ℕ} {μ : Perm (Fin (n + 2))}
    (hμ : μ (Fin.last (n + 1)) = 0) (w : Fin (n + 2)) :
    w ∈ ((Fin.revPerm : Perm (Fin (n + 2))) * μ).descentTopSet ↔
      w.rev ≠ 0 ∧ w.rev ∉ μ.descentTopSet := by
  rw [mem_descentTopSet_iff_symm_add_one, mem_descentTopSet_iff_symm_add_one]
  have hsymm : ((Fin.revPerm : Perm (Fin (n + 2))) * μ).symm w = μ.symm w.rev := by
    rw [Equiv.symm_apply_eq]; simp [Perm.mul_apply]
  rw [hsymm]
  by_cases hw0 : w.rev = 0
  · rw [show μ.symm w.rev = Fin.last (n + 1) from
      μ.injective (by rw [μ.apply_symm_apply, hw0, hμ])]; simp [hw0]
  · have hne_last : μ.symm w.rev ≠ Fin.last (n + 1) :=
      fun heq ↦ hw0 (by rw [← μ.apply_symm_apply w.rev, heq, hμ])
    have h1ne0 : (1 : Fin (n + 2)) ≠ 0 := fun heq ↦ by
      have hv := congr_arg Fin.val heq; rw [val_one_fin_succ_succ] at hv; simp at hv
    have hidx_ne : μ.symm w.rev + 1 ≠ μ.symm w.rev := fun heq ↦ h1ne0 <| by
      calc (1 : Fin (n + 2)) = (μ.symm w.rev + 1) - μ.symm w.rev := by abel
        _ = 0 := by rw [heq, sub_self]
    have hval_ne : μ (μ.symm w.rev + 1) ≠ w.rev :=
      fun heq ↦ hidx_ne (μ.injective (by rw [heq, μ.apply_symm_apply]))
    have hrev_lt : ((Fin.revPerm : Perm (Fin (n + 2))) * μ) (μ.symm w.rev + 1) < w ↔
        ¬ μ (μ.symm w.rev + 1) < w.rev := by
      simp only [Perm.mul_apply, Fin.revPerm_apply]
      have hlt_iff := Fin.rev_lt_rev (i := μ (μ.symm w.rev + 1)) (j := w.rev)
      rw [Fin.rev_rev] at hlt_iff; rw [hlt_iff, not_lt, le_iff_lt_or_eq]
      exact ⟨Or.inl, fun h ↦ h.resolve_right hval_ne.symm⟩
    rw [hrev_lt]; simp [hw0, hne_last]

/-- For $K \subseteq [2, n + 1]$ and $L = [2, n + 1] \setminus K$, applying `Fin.revPerm * ·` to
$\mu \in R(n + 1, L \cup \{n + 2\}) \cap \mathfrak{S}_{n+2}^{n+2 \to 1}$ yields descent-top set
$\tau_n(K)$. -/
theorem descentTopNatSet_revPerm_mul_eq_tauSet {n : ℕ} {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) {μ : Perm (Fin (n + 2))}
    (hμ0 : μ (Fin.last (n + 1)) = 0)
    (hμdt : descentTopNatSet μ = insert (n + 2) (Finset.Icc 2 (n + 1) \ K)) :
    descentTopNatSet ((Fin.revPerm : Perm (Fin (n + 2))) * μ) = tauSet n K := by
  let ν : Perm (Fin (n + 2)) := (Fin.revPerm : Perm (Fin (n + 2))) * μ
  have hνlast : ν (Fin.last (n + 1)) = Fin.last (n + 1) := by simp [ν, Perm.mul_apply, hμ0]
  have hsub_lhs : descentTopNatSet ν ⊆ Finset.Icc 2 (n + 1) := fun x hx ↦ by
    have hb := Finset.mem_Icc.mp (descentTopNatSet_subset_Icc ν hx)
    have hne : x ≠ n + 2 := fun heq ↦
      (succ_succ_mem_descentTopNatSet_iff ν).mp (heq ▸ hx) hνlast
    rw [Finset.mem_Icc]; omega
  ext x; by_cases hx : x ∈ Finset.Icc 2 (n + 1)
  · have hxb := Finset.mem_Icc.mp hx
    let w : Fin (n + 2) := ⟨x - 1, by omega⟩
    have hw_shift : shiftOneEmb (n + 2) w = x := by simp only [shiftOneEmb_apply, w]; omega
    have hlhs : x ∈ descentTopNatSet ν ↔ w ∈ ν.descentTopSet := by
      rw [descentTopNatSet_def, ← hw_shift, Finset.mem_map']
    rw [hlhs, mem_descentTopSet_revPerm_mul_iff hμ0, mem_tauSet_iff_of_subset_Icc hK hx]
    have hw_rev_shift : shiftOneEmb (n + 2) w.rev = tauMap n x := by rw [shiftOneEmb_rev, hw_shift]
    have htau_mem : tauMap n x ∈ Finset.Icc 2 (n + 1) := tauMap_mem_Icc hx
    have htau_bounds := Finset.mem_Icc.mp htau_mem
    have hw_rev_ne0 : w.rev ≠ 0 := fun heq ↦ by
      rw [heq, shiftOneEmb_apply] at hw_rev_shift
      simp only [Fin.val_zero, zero_add] at hw_rev_shift; omega
    have hw_rev_dt : w.rev ∈ μ.descentTopSet ↔ tauMap n x ∈ descentTopNatSet μ := by
      rw [descentTopNatSet_def, ← hw_rev_shift, Finset.mem_map']
    rw [hw_rev_dt, hμdt, Finset.mem_insert, Finset.mem_sdiff]
    exact ⟨fun ⟨_, hnot⟩ ↦ by by_contra hnK; exact hnot (Or.inr ⟨htau_mem, hnK⟩),
      fun hK' ↦ ⟨hw_rev_ne0, fun h ↦ h.elim (by omega) fun ⟨_, hnK⟩ ↦ hnK hK'⟩⟩
  · exact iff_of_false (fun h ↦ hx (hsub_lhs h)) (fun h ↦ hx (tauSet_subset_Icc hK h))

private lemma mem_conditionedPerms_revPerm_mul_iff {n : ℕ} {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) (μ : Perm (Fin (n + 2))) :
    μ ∈ conditionedPerms (exactDescentSet (n + 1) (insert (n + 2) (Finset.Icc 2 (n + 1) \ K)))
        (Fin.last (n + 1)) 0 ↔
      (Fin.revPerm : Perm (Fin (n + 2))) * μ ∈ exactDescentSet (n + 1) (tauSet n K) := by
  rw [mem_conditionedPerms_iff, mem_exactDescentSet_iff, mem_exactDescentSet_iff]
  refine ⟨fun ⟨hdt, h0⟩ ↦ descentTopNatSet_revPerm_mul_eq_tauSet hK h0 hdt, fun hνdt ↦ ?_⟩
  let ν : Perm (Fin (n + 2)) := (Fin.revPerm : Perm (Fin (n + 2))) * μ
  have hνlast : ν (Fin.last (n + 1)) = Fin.last (n + 1) :=
    apply_last_eq_last_of_notMem_descentTopNatSet ν fun hm ↦ by
      rw [show descentTopNatSet ν = tauSet n K from hνdt] at hm
      have hb := Finset.mem_Icc.mp (tauSet_subset_Icc hK hm); omega
  have hμ0 : μ (Fin.last (n + 1)) = 0 := by
    simpa [ν, Perm.mul_apply] using congr_arg Fin.rev hνlast
  refine ⟨?_, hμ0⟩
  have hn2_mem : n + 2 ∈ descentTopNatSet μ := (succ_succ_mem_descentTopNatSet_iff μ).mpr
    (hμ0 ▸ fun heq ↦ by have hv := congr_arg Fin.val heq.symm; simp at hv)
  let L' := (descentTopNatSet μ).erase (n + 2)
  have hL'sub : L' ⊆ Finset.Icc 2 (n + 1) := fun x hx ↦ by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    have hb := Finset.mem_Icc.mp (descentTopNatSet_subset_Icc μ hmem); rw [Finset.mem_Icc]; omega
  let K' := Finset.Icc 2 (n + 1) \ L'
  have hμdt' : descentTopNatSet μ = insert (n + 2) (Finset.Icc 2 (n + 1) \ K') :=
    (Finset.sdiff_sdiff_eq_self hL'sub).symm ▸ (Finset.insert_erase hn2_mem).symm
  have hrev := (descentTopNatSet_revPerm_mul_eq_tauSet Finset.sdiff_subset hμ0 hμdt').symm.trans
    hνdt
  have hK'eq : K' = K := (tauSet_tauSet Finset.sdiff_subset).symm.trans
    ((congr_arg (tauSet n) hrev).trans (tauSet_tauSet hK))
  rwa [hK'eq] at hμdt'

/-- Bijection $R(n + 1, ([2, n + 1] \setminus K) \cup \{n + 2\}) \cap
\mathfrak{S}_{n+2}^{n+2 \to 1} \xrightarrow{\sim} R(n + 1, \tau_n(K))$. -/
def step3TauEquiv (n : ℕ) {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    {μ // μ ∈ conditionedPerms
      (exactDescentSet (n + 1) (insert (n + 2) (Finset.Icc 2 (n + 1) \ K)))
      (Fin.last (n + 1)) 0} ≃
      {ν // ν ∈ exactDescentSet (n + 1) (tauSet n K)} :=
  (Equiv.mulLeft (Fin.revPerm : Perm (Fin (n + 2)))).subtypeEquiv
    (mem_conditionedPerms_revPerm_mul_iff hK)

/-- Combinatorial bijection $R(n, [2, n + 1] \setminus K) \xrightarrow{\sim} R(n, \tau_n(K))$. -/
def exactDescentMirrorEquiv (n : ℕ) {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    {σ // σ ∈ exactDescentSet n (Finset.Icc 2 (n + 1) \ K)} ≃
      {σ // σ ∈ exactDescentSet n (tauSet n K)} :=
  (step2CutEquiv n Finset.sdiff_subset).trans
    ((step3TauEquiv n hK).trans (step1LiftEquiv n (tauSet_subset_Icc hK)).symm)

/-- For every $n \in \mathbb{N}$ and $K \subseteq [2, n + 1]$,
$|R(n, [2, n + 1] \setminus K)| = |R(n, \tau_n(K))|$. -/
theorem card_exactDescentSet_sdiff_eq_tauSet (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card =
      (exactDescentSet n (tauSet n K)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (exactDescentMirrorEquiv n hK)

/-! ### Multivariate Eulerian mirrorpalindromicity -/

private lemma card_filter_activeDescentTopSet_eq_univ (n : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ activeDescentTopSet σ = Finset.univ).card =
      1 := by
  have hfilt : (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦
      activeDescentTopSet σ = Finset.univ) =
      Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ.descentCount = n := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_eq_iff_eq_univ,
      Fintype.card_fin, card_activeDescentTopSet]
  rw [hfilt]
  have hcoeff := coeff_univariateEulerianPoly ℕ n n
  have hsum_coeff : (univariateEulerianPoly ℕ n).coeff n =
      ∑ σ : Perm (Fin (n + 1)), ((Polynomial.X : ℕ[X]) ^ σ.descentCount).coeff n :=
    univariateEulerianPoly_def ℕ n ▸ map_sum (Polynomial.lcoeff ℕ n) _ _
  rw [hsum_coeff] at hcoeff; simp only [Polynomial.coeff_X_pow, Nat.cast_id] at hcoeff
  have hsum : (∑ x : Perm (Fin (n + 1)), if n = x.descentCount then 1 else 0) =
      (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ.descentCount = n).card := by
    rw [Finset.card_filter]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [eq_comm]
  rw [hsum] at hcoeff; simpa using hcoeff.trans (Nat.eulerianNumber_pred (Nat.succ_pos n))

private lemma eq_finsetExponent_support_of_le {ι : Type*} {U : Finset ι}
    {d : ι →₀ ℕ} (hd : d ≤ finsetExponent U) : d = finsetExponent d.support := by
  classical
  ext i; rw [finsetExponent_apply]
  have hdi : d i ≤ 1 := le_trans (hd i) (by simp only [finsetExponent_apply]; split_ifs <;> omega)
  by_cases hi : i ∈ d.support
  · have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi; simp only [hi, ↓reduceIte]; omega
  · simp [hi, Finsupp.notMem_support_iff.mp hi]

private lemma finsetExponent_sdiff {ι : Type*} [DecidableEq ι] {U S : Finset ι} (hS : S ⊆ U) :
    finsetExponent U - finsetExponent S = finsetExponent (U \ S) := by
  ext i; simp only [Finsupp.tsub_apply, finsetExponent_apply, Finset.mem_sdiff]
  by_cases hiU : i ∈ U
  · by_cases hiS : i ∈ S <;> simp [hiU, hiS]
  · simp [hiU, show i ∉ S from fun h ↦ hiU (hS h)]

private lemma cofactorExponent_sum_setMonomial {ι : Type*} [DecidableEq ι]
    (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ} (U : Finset ι)
    (f : Perm (Fin (n + 1)) → Finset ι) (hsub : ∀ σ, f σ ⊆ U)
    (hcard : (Finset.univ.filter fun σ ↦ f σ = U).card = 1) :
    cofactorExponent (∑ σ : Perm (Fin (n + 1)), setMonomial R (f σ)) = finsetExponent U := by
  have hcoeff : (∑ σ : Perm (Fin (n + 1)), setMonomial R (f σ)).coeff (finsetExponent U) = 1 := by
    rw [MvPolynomial.coeff_sum]
    simp only [coeff_setMonomial, finsetExponent_injective.eq_iff, Finset.sum_boole, hcard,
      Nat.cast_one]
  refine le_antisymm ?_ (le_cofactorExponent_of_mem_support
    (MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero)))
  rw [cofactorExponent_def, Finset.sup_le_iff]; intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum _ _ m] at hm
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_setMonomial] at hσ; split_ifs at hσ with heq
  · subst heq; intro i; simp only [id_eq, finsetExponent_apply]
    by_cases hi : i ∈ f σ
    · simp only [hi, hsub σ hi, ↓reduceIte]; exact Nat.le_refl 1
    · simp only [hi, ↓reduceIte]; exact Nat.zero_le _
  · exact absurd rfl hσ

private lemma mvReciprocal_sum_setMonomial {ι : Type*} [DecidableEq ι]
    (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ} (U : Finset ι)
    (f : Perm (Fin (n + 1)) → Finset ι) (hsub : ∀ σ, f σ ⊆ U)
    (hcard : (Finset.univ.filter fun σ ↦ f σ = U).card = 1) :
    mvReciprocal (∑ σ : Perm (Fin (n + 1)), setMonomial R (f σ)) =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (U \ f σ) := by
  ext m
  rw [coeff_mvReciprocal, cofactorExponent_sum_setMonomial R U f hsub hcard,
    MvPolynomial.coeff_sum]
  simp only [coeff_setMonomial]
  split_ifs with hm
  · have hsub_U : m.support ⊆ U := fun i hi ↦ by
      have hmi := hm i; rw [Finsupp.mem_support_iff] at hi; simp only [finsetExponent_apply] at hmi
      by_cases hiU : i ∈ U
      · exact hiU
      · simp only [hiU, ↓reduceIte, Nat.le_zero] at hmi; exact absurd hmi hi
    rw [eq_finsetExponent_support_of_le hm, finsetExponent_sdiff hsub_U, MvPolynomial.coeff_sum]
    simp only [coeff_setMonomial, finsetExponent_injective.eq_iff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hiff : f σ = U \ m.support ↔ U \ f σ = m.support :=
      ⟨fun h ↦ by rw [h, Finset.sdiff_sdiff_eq_self hsub_U],
       fun h ↦ by rw [← h, Finset.sdiff_sdiff_eq_self (hsub σ)]⟩
    simp [hiff]
  · rw [MvPolynomial.coeff_sum]
    refine (Finset.sum_eq_zero (M := R) fun σ _ ↦ ?_).symm
    have hne : finsetExponent (U \ f σ) ≠ m := fun heq ↦ hm fun i ↦ by
      rw [← heq]; simp only [finsetExponent_apply]
      by_cases h : i ∈ U \ f σ
      · simp only [h, Finset.sdiff_subset h, ↓reduceIte]; exact Nat.le_refl 1
      · simp only [h, ↓reduceIte]; exact Nat.zero_le _
    simp [coeff_setMonomial, hne]

/-- Over a nontrivial commutative semiring, the cofactor exponent of `activeEulerianPoly R n` is
the all-ones exponent `finsetExponent Finset.univ`. -/
@[simp] theorem cofactorExponent_activeEulerianPoly (R : Type*) [CommSemiring R] [Nontrivial R]
    (n : ℕ) :
    cofactorExponent (activeEulerianPoly R n) = finsetExponent Finset.univ :=
  activeEulerianPoly_def R n ▸ cofactorExponent_sum_setMonomial R Finset.univ activeDescentTopSet
    (fun _ ↦ Finset.subset_univ _) (card_filter_activeDescentTopSet_eq_univ n)

/-- Over a nontrivial commutative semiring, `mvReciprocal (activeEulerianPoly R n)` expands as
$\sum_{\sigma \in \mathfrak{S}_{n+1}} \prod_{i \notin \mathcal{DT}(\sigma)} x_i$. -/
theorem mvReciprocal_activeEulerianPoly_eq_sum (R : Type*) [CommSemiring R] [Nontrivial R]
    (n : ℕ) :
    mvReciprocal (activeEulerianPoly R n) =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (Finset.univ \ activeDescentTopSet σ) :=
  activeEulerianPoly_def R n ▸ mvReciprocal_sum_setMonomial R Finset.univ activeDescentTopSet
    (fun _ ↦ Finset.subset_univ _) (card_filter_activeDescentTopSet_eq_univ n)

/-- `MvPolynomial.rename Fin.rev (activeEulerianPoly R n)` expands as
$\sum_{\sigma \in \mathfrak{S}_{n+1}} \prod_{i \in \mathcal{DT}(\sigma)} x_{\tau(i)}$. -/
theorem rename_rev_activeEulerianPoly_eq_sum (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial.rename Fin.rev (activeEulerianPoly R n) =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R ((activeDescentTopSet σ).image Fin.rev) := by
  rw [activeEulerianPoly_def, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [setMonomial_def, setMonomial_def, map_prod,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.rev_injective h)]; simp

/-- Order-preserving $1$-based shift `Fin n ↪ ℕ` sending active index `j` to `j.val + 2`. -/
def activeToNatEmb (n : ℕ) : Fin n ↪ ℕ := (Fin.succEmb n).trans (shiftOneEmb (n + 1))
theorem activeToNatEmb_def (n : ℕ) :
    activeToNatEmb n = (Fin.succEmb n).trans (shiftOneEmb (n + 1)) := by rfl
@[simp] theorem activeToNatEmb_apply (n : ℕ) (j : Fin n) : activeToNatEmb n j = j.val + 2 := by
  simp [activeToNatEmb]

private lemma map_activeToNatEmb_univ (n : ℕ) :
    (Finset.univ : Finset (Fin n)).map (activeToNatEmb n) = Finset.Icc 2 (n + 1) := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, activeToNatEmb_apply, true_and, Finset.mem_Icc]
  exact ⟨fun ⟨j, h⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨⟨x - 2, by omega⟩, by simp only; omega⟩⟩
private lemma map_activeToNatEmb_activeDescentTopSet {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (activeDescentTopSet σ).map (activeToNatEmb n) = descentTopNatSet σ := by
  rw [activeToNatEmb_def, ← Finset.map_map, map_succEmb_activeDescentTopSet, descentTopNatSet_def]
private lemma map_activeToNatEmb_image_rev {n : ℕ} (S : Finset (Fin n)) :
    (S.image Fin.rev).map (activeToNatEmb n) = tauSet n (S.map (activeToNatEmb n)) := by
  ext x; simp only [Finset.mem_map, Finset.mem_image, activeToNatEmb_apply, tauSet_def,
    tauMap_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j.val + 2, ⟨j, hj, rfl⟩, by simp only [Fin.val_rev]; omega⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j.rev, ⟨j, hj, rfl⟩, by simp only [Fin.val_rev]; omega⟩

/-- Coefficient of $\mathbf{x}^S$ in $\mathrm{rec}(A_n)(\mathbf{x})$ equals
$|R(n, [2, n + 1] \setminus K)|$ for $K = \{j + 2 \mid j \in S\}$. -/
theorem coeff_mvReciprocal_activeEulerianPoly_finsetExponent (R : Type*) [CommSemiring R]
    [Nontrivial R] (n : ℕ) (S : Finset (Fin n)) :
    (mvReciprocal (activeEulerianPoly R n)).coeff (finsetExponent S) =
      ((exactDescentSet n (Finset.Icc 2 (n + 1) \ S.map (activeToNatEmb n))).card : R) := by
  rw [mvReciprocal_activeEulerianPoly_eq_sum, MvPolynomial.coeff_sum]
  simp only [coeff_setMonomial, finsetExponent_injective.eq_iff]
  have hiff : ∀ σ : Perm (Fin (n + 1)),
      Finset.univ \ activeDescentTopSet σ = S ↔
        σ ∈ exactDescentSet n (Finset.Icc 2 (n + 1) \ S.map (activeToNatEmb n)) := fun σ ↦ by
    rw [mem_exactDescentSet_iff, ← map_activeToNatEmb_activeDescentTopSet,
      ← map_activeToNatEmb_univ n, ← Finset.map_sdiff, Finset.map_inj]
    exact ⟨fun h ↦ by rw [← h, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)],
      fun h ↦ by rw [h, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]⟩
  simp only [hiff, Finset.sum_boole]; congr 2; ext σ; simp

/-- Coefficient of $\mathbf{x}^S$ in $A_n(\mathrm{mirror}(\mathbf{x}))$ equals $|R(n, \tau_n(K))|$
for $K = \{j + 2 \mid j \in S\}$. -/
theorem coeff_rename_rev_activeEulerianPoly_finsetExponent (R : Type*) [CommSemiring R]
    (n : ℕ) (S : Finset (Fin n)) :
    (MvPolynomial.rename Fin.rev (activeEulerianPoly R n)).coeff (finsetExponent S) =
      ((exactDescentSet n (tauSet n (S.map (activeToNatEmb n)))).card : R) := by
  rw [rename_rev_activeEulerianPoly_eq_sum, MvPolynomial.coeff_sum]
  simp only [coeff_setMonomial, finsetExponent_injective.eq_iff]
  have hiff : ∀ σ : Perm (Fin (n + 1)),
      (activeDescentTopSet σ).image Fin.rev = S ↔
        σ ∈ exactDescentSet n (tauSet n (S.map (activeToNatEmb n))) := fun σ ↦ by
    rw [mem_exactDescentSet_iff, ← map_activeToNatEmb_activeDescentTopSet,
      ← map_activeToNatEmb_image_rev, Finset.map_inj]
    exact ⟨fun h ↦ by subst h; ext j; simp, fun h ↦ by rw [h]; ext j; simp⟩
  simp only [hiff, Finset.sum_boole]; congr 2; ext σ; simp

/-- Multivariate Eulerian mirrorpalindromicity: $A_n(x_2, \dots, x_{n+1})$ is mirrorpalindromic
over any commutative semiring $R$. -/
theorem isMirrorPalindromic_activeEulerianPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    IsMirrorPalindromic (activeEulerianPoly R n) := by
  rw [isMirrorPalindromic_iff]; ext d; nontriviality R
  by_cases hd : d ≤ finsetExponent (Finset.univ : Finset (Fin n))
  · have hsub : d.support.map (activeToNatEmb n) ⊆ Finset.Icc 2 (n + 1) :=
      map_activeToNatEmb_univ n ▸ Finset.map_subset_map.mpr (Finset.subset_univ _)
    rw [eq_finsetExponent_support_of_le hd,
      coeff_mvReciprocal_activeEulerianPoly_finsetExponent,
      coeff_rename_rev_activeEulerianPoly_finsetExponent,
      card_exactDescentSet_sdiff_eq_tauSet n hsub]
  · have hzero (g : Perm (Fin (n + 1)) → Finset (Fin n)) :
        (∑ σ : Perm (Fin (n + 1)), setMonomial R (g σ)).coeff d = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero (M := R) fun σ _ ↦ ?_
      have hne : finsetExponent (g σ) ≠ d := fun heq ↦ hd fun i ↦ by
        rw [← heq]; simp only [finsetExponent_apply, Finset.mem_univ, ↓reduceIte]
        split_ifs <;> omega
      simp [coeff_setMonomial, hne]
    rw [mvReciprocal_activeEulerianPoly_eq_sum R n, rename_rev_activeEulerianPoly_eq_sum R n,
      hzero, hzero]

/-- Multivariate Eulerian mirrorpalindromicity over $\mathbb{R}$. -/
theorem isMirrorPalindromic_activeEulerianPoly_real (n : ℕ) :
    IsMirrorPalindromic (activeEulerianPoly ℝ n) := isMirrorPalindromic_activeEulerianPoly ℝ n

/-- Variable permutation on `Fin (n + 1)` fixing `0` ($x_1$) and reversing active indices. -/
def activeMirrorPerm (n : ℕ) : Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j ↦ j.rev.succ)
  invFun := Fin.cases 0 (fun j ↦ j.rev.succ)
  left_inv x := by refine Fin.cases ?_ (fun j ↦ ?_) x <;> simp
  right_inv x := by refine Fin.cases ?_ (fun j ↦ ?_) x <;> simp
theorem activeMirrorPerm_def (n : ℕ) :
    (activeMirrorPerm n : Fin (n + 1) → Fin (n + 1)) = Fin.cases 0 (fun j ↦ j.rev.succ) := by rfl
@[simp] theorem activeMirrorPerm_zero (n : ℕ) : activeMirrorPerm n 0 = 0 := by rfl
@[simp] theorem activeMirrorPerm_succ (n : ℕ) (j : Fin n) :
    activeMirrorPerm n j.succ = j.rev.succ := by rfl

/-- Mirrorpalindromicity of `multivariateEulerianPoly R n` (with ghost variable $x_1$). -/
theorem mvReciprocal_multivariateEulerianPoly_eq_rename (R : Type*) [CommSemiring R] (n : ℕ) :
    mvReciprocal (multivariateEulerianPoly R n) =
      MvPolynomial.rename (activeMirrorPerm n) (multivariateEulerianPoly R n) := by
  have hrhs_eq : MvPolynomial.rename (activeMirrorPerm n) (multivariateEulerianPoly R n) =
      MvPolynomial.rename Fin.succ (mvReciprocal (activeEulerianPoly R n)) := by
    rw [← rename_succ_activeEulerianPoly R n, MvPolynomial.rename_rename,
      isMirrorPalindromic_iff.mp (isMirrorPalindromic_activeEulerianPoly R n),
      MvPolynomial.rename_rename]; rfl
  rw [hrhs_eq]; ext m; nontriviality R
  let U₀ : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map (Fin.succEmb n)
  have hsub : ∀ σ : Perm (Fin (n + 1)), σ.descentTopSet ⊆ U₀ := fun σ ↦ by
    rw [← map_succEmb_activeDescentTopSet σ]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hcard : (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ.descentTopSet = U₀).card = 1 := by
    have hfilt : (Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ σ.descentTopSet = U₀) =
        Finset.univ.filter fun σ : Perm (Fin (n + 1)) ↦ activeDescentTopSet σ = Finset.univ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₀,
        ← map_succEmb_activeDescentTopSet, Finset.map_inj]
    rw [hfilt, card_filter_activeDescentTopSet_eq_univ]
  have hlhs : mvReciprocal (multivariateEulerianPoly R n) =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (U₀ \ σ.descentTopSet) :=
    multivariateEulerianPoly_def R n ▸ mvReciprocal_sum_setMonomial R U₀ Perm.descentTopSet
      hsub hcard
  have hrhs : MvPolynomial.rename Fin.succ (mvReciprocal (activeEulerianPoly R n)) =
      ∑ σ : Perm (Fin (n + 1)), setMonomial R (U₀ \ σ.descentTopSet) := by
    rw [mvReciprocal_activeEulerianPoly_eq_sum R n, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← map_succEmb_activeDescentTopSet σ, ← Finset.map_sdiff, setMonomial_def, setMonomial_def,
      map_prod, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.rename_X Fin.succ j
  rw [hlhs, hrhs]

end Papers.arxiv_2601_15527
