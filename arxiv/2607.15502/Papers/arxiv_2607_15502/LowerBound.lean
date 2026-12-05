module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "Sharp Bounds for Discrete
   Cube Skeletons", arXiv:2607.15502v2, https://arxiv.org/abs/2607.15502. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_15502.Defs

import Papers.arxiv_2607_15502.CofactorEstimate

/-!
# The Endpoint Lower Bound for Discrete Cube Skeleta

This module formalizes the local--global strong-induction proof of the endpoint cardinality lower
bound $|B| \ge c_{n,k}|S|^\beta$ for finite families of filled axis-parallel discrete $k$-skeleta
in $\mathbb{Z}^n$, together with its existential-radius corollary and the resulting lower bound on
the extremal function $F_{n,k}(N)$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.15502».exists_pos_const_skeleton_card_lower`: for $0 \le k < n$, there exists
  $c > 0$ such that any finite sets $B, S \subseteq \mathbb{Z}^n$ and positive integer radii
  $r_x \ge 1$ with $\mathcal{S}_k(x, r_x) \subseteq B$ for all $x \in S$ satisfy
  $c\,|S|^{\beta} \le |B|$, where $\beta = 1 - (n - k) / (2n^2)$.
* `Papers.«arxiv-2607.15502».exists_pos_const_skeleton_card_lower_exists_radius`: existential-radius
  formulation of the endpoint lower bound when each $x \in S$ admits some positive integer radius
  $r \ge 1$ with $\mathcal{S}_k(x, r) \subseteq B$.
* `Papers.«arxiv-2607.15502».exists_pos_const_minSkeletonCard_lower`: for $0 \le k < n$, there
  exists $c > 0$ such that $c\,N^{\beta} \le F_{n,k}(N)$ for every integer $N \ge 1$.

## Source correspondence

In `main.tex` (`arXiv:2607.15502v2`):
* Section 4, `\label{prop:lower}` (Proposition 4.1, strong induction splitting at $L = a N^{1/n}$
  into large-radius cofactor faces and small-radius lattice cells):
  `exists_pos_const_skeleton_card_lower`,
  `exists_pos_const_skeleton_card_lower_exists_radius`.
* Section 5, lower-bound half of `\label{thm:main}`:
  `exists_pos_const_minSkeletonCard_lower`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2607_15502

/-! ### Parameter selection for the inductive contraction -/

/-- For `1 ≤ n` and `β < 1`, there exists `a ∈ (0, 1)` such that `ρ = (2 * a) ^ n` lies in `(0, 1)`
and satisfies `2 * 3 ^ n * ρ ^ (1 - β) = 1`. -/
private lemma exists_contraction_params {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : β < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 0 < (2 * a) ^ n ∧ (2 * a) ^ n < 1 ∧
      2 * (3 : ℝ) ^ n * ((2 * a) ^ n) ^ (1 - β) = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  let t : ℝ := (n : ℝ) * (1 - β)
  have ht_pos : 0 < t := mul_pos hn_pos h1β
  let M : ℝ := 2 * (3 : ℝ) ^ n
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hM_gt_one : 1 < M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  let a : ℝ := (1 / 2 : ℝ) * M ^ (-1 / t)
  have h2a : 2 * a = M ^ (-1 / t) := by dsimp [a]; ring
  have h2a_pos : 0 < 2 * a := by
    rw [h2a]
    exact Real.rpow_pos_of_pos hM_pos _
  have h2a_lt_one : 2 * a < 1 := by
    rw [h2a]
    exact Real.rpow_lt_one_of_one_lt_of_neg hM_gt_one (div_neg_of_neg_of_pos (by norm_num) ht_pos)
  refine ⟨a, by linarith, by linarith, pow_pos h2a_pos n,
    pow_lt_one₀ h2a_pos.le h2a_lt_one (by omega), ?_⟩
  change M * ((2 * a) ^ n) ^ (1 - β) = 1
  rw [← Real.rpow_natCast (2 * a) n, ← Real.rpow_mul h2a_pos.le, h2a, ← Real.rpow_mul hM_pos.le]
  have hexp : -1 / t * ((n : ℝ) * (1 - β)) = -1 := div_mul_cancel₀ (-1) ht_pos.ne'
  rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hM_pos.ne']

/-! ### Large-radius branch: cofactor projections and disjoint parallel faces -/

/-- The `I`-cofactor set `{x_I + r_x • σ : x ∈ T, σ ∈ {±1}^ℓ} ⊆ ℤ^ℓ` for an `ℓ`-element coordinate
subset `I ⊆ Fin n`. -/
private def cofactorSet {n ℓ : ℕ} (I : Finset (Fin n)) (hI : I.card = ℓ)
    (T : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ) : Finset (Fin ℓ → ℤ) :=
  T.biUnion fun x ↦
    (Fintype.piFinset fun _ : Fin ℓ ↦ ({(-1 : ℤ), 1} : Finset ℤ)).image fun σ ↦
      coordProj I hI x + (r x : ℤ) • σ

private lemma mem_cofactorSet {n ℓ : ℕ} {I : Finset (Fin n)} {hI : I.card = ℓ}
    {T : Finset (Fin n → ℤ)} {r : (Fin n → ℤ) → ℕ} {u : Fin ℓ → ℤ} :
    u ∈ cofactorSet I hI T r ↔
      ∃ x ∈ T, ∃ σ : Fin ℓ → ℤ,
        (∀ m : Fin ℓ, σ m = -1 ∨ σ m = 1) ∧ coordProj I hI x + (r x : ℤ) • σ = u := by
  simp [cofactorSet, Finset.mem_biUnion, Finset.mem_image, Fintype.mem_piFinset]

/-- Averaging the cofactor estimate over `ℓ`-subsets `I` of `Fin n` (`ℓ = n - k`) selects a single
orientation `I` whose cofactor set has cardinality at least
`(n.choose ℓ)⁻¹ * 2 ^ (ℓ / (2n) - γ) * N ^ γ` whenever `(N : ℝ) / 2 ≤ T.card`. -/
private lemma exists_card_cofactorSet_ge {n k N : ℕ} (hkn : k < n) {T : Finset (Fin n → ℤ)}
    {r : (Fin n → ℤ) → ℕ} (hr : ∀ x ∈ T, 1 ≤ r x) (hT : (N : ℝ) / 2 ≤ (T.card : ℝ)) :
    ∃ (I : Finset (Fin n)) (hI : I.card = n - k),
      (Nat.choose n (n - k) : ℝ)⁻¹ *
        (2 : ℝ) ^ (((n - k : ℕ) : ℝ) / (2 * (n : ℝ)) - cofactorExponent n k) *
          (N : ℝ) ^ cofactorExponent n k ≤ ((cofactorSet I hI T r).card : ℝ) := by
  classical
  set ℓ : ℕ := n - k
  have hℓ : 1 ≤ ℓ := by omega
  have hℓn : ℓ ≤ n := Nat.sub_le n k
  let ℐ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  let A_Z : Finset (Fin ℓ → ℤ) :=
    ℐ.attach.biUnion fun Imem ↦ cofactorSet Imem.1 (Finset.mem_powersetCard.mp Imem.2).2 T r
  let castℓ : (Fin ℓ → ℤ) → (Fin ℓ → ℝ) := fun u j ↦ (u j : ℝ)
  let castn : (Fin n → ℤ) → (Fin n → ℝ) := fun x i ↦ (x i : ℝ)
  have hcastℓ_inj : Function.Injective castℓ := fun u v huv ↦
    funext fun j ↦ Int.cast_injective (congr_fun huv j)
  have hcastn_inj : Function.Injective castn := fun x y hxy ↦
    funext fun i ↦ Int.cast_injective (congr_fun hxy i)
  have hcof : ∀ z ∈ T.image castn, ∃ rad : ℝ, 0 < rad ∧
      ∀ (I : Finset (Fin n)) (hI : I.card = ℓ) (σ : Fin ℓ → ℝ),
        (∀ j : Fin ℓ, σ j = 1 ∨ σ j = -1) →
          coordProj I hI z + rad • σ ∈ A_Z.image castℓ := by
    intro z hz
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hz
    have hrx : (0 : ℝ) < (r x : ℝ) := Nat.cast_pos.mpr (hr x hxT)
    refine ⟨(r x : ℝ), hrx, fun I hI σ hσ ↦ ?_⟩
    let σZ : Fin ℓ → ℤ := fun j ↦ if σ j = 1 then 1 else -1
    have hσZ_signs : ∀ j : Fin ℓ, σZ j = -1 ∨ σZ j = 1 := fun j ↦ by
      dsimp only [σZ]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hσZ_cast : ∀ j : Fin ℓ, (σZ j : ℝ) = σ j := fun j ↦ by
      dsimp only [σZ]
      split_ifs with hj
      · simp [hj]
      · rcases hσ j with h1 | hm1
        · exact absurd h1 hj
        · simp [hm1]
    have hImem : I ∈ ℐ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
    have hu_mem : coordProj I hI x + (r x : ℤ) • σZ ∈ A_Z := by
      refine Finset.mem_biUnion.mpr ⟨⟨I, hImem⟩, Finset.mem_attach ℐ ⟨I, hImem⟩, ?_⟩
      exact mem_cofactorSet.mpr ⟨x, hxT, σZ, hσZ_signs, rfl⟩
    refine Finset.mem_image.mpr ⟨coordProj I hI x + (r x : ℤ) • σZ, hu_mem, ?_⟩
    ext j
    simp [castℓ, castn, coordProj_apply, hσZ_cast j]
  have hAZ_bound := two_rpow_mul_card_rpow_le_of_cofactors hℓ hℓn hcof
  rw [Finset.card_image_of_injective T hcastn_inj,
    Finset.card_image_of_injective A_Z hcastℓ_inj] at hAZ_bound
  have hγ_eq : (ℓ : ℝ) * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) = cofactorExponent n k := by
    rw [cofactorExponent_def, Nat.cast_sub hkn.le]
  rw [hγ_eq] at hAZ_bound
  set γ : ℝ := cofactorExponent n k
  have hγ_nn : 0 ≤ γ := (cofactorExponent_pos hkn).le
  have hN2_rpow : ((N : ℝ) / 2) ^ γ ≤ (T.card : ℝ) ^ γ :=
    Real.rpow_le_rpow (by positivity) hT hγ_nn
  have hc0_eq :
      (2 : ℝ) ^ ((ℓ : ℝ) / (2 * (n : ℝ)) - γ) * (N : ℝ) ^ γ =
        (2 : ℝ) ^ ((ℓ : ℝ) / (2 * (n : ℝ))) * ((N : ℝ) / 2) ^ γ := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.div_rpow (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 2) γ]
    ring
  have hc0_le_AZ : (2 : ℝ) ^ ((ℓ : ℝ) / (2 * (n : ℝ)) - γ) * (N : ℝ) ^ γ ≤ (A_Z.card : ℝ) := by
    rw [hc0_eq]
    exact (mul_le_mul_of_nonneg_left hN2_rpow (by positivity)).trans hAZ_bound
  have hAZ_sum : (A_Z.card : ℝ) ≤
      ∑ Imem ∈ ℐ.attach,
        ((cofactorSet Imem.1 (Finset.mem_powersetCard.mp Imem.2).2 T r).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hℐ_card : ℐ.attach.card = Nat.choose n ℓ := by
    simp [ℐ, Finset.card_powersetCard]
  have hch_pos : 0 < Nat.choose n ℓ := Nat.choose_pos hℓn
  have hch_real_ne : (Nat.choose n ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
  have hℐ_ne : ℐ.attach.Nonempty := Finset.card_pos.mp (hℐ_card ▸ hch_pos)
  let val : ℝ :=
    (Nat.choose n ℓ : ℝ)⁻¹ * (2 : ℝ) ^ ((ℓ : ℝ) / (2 * (n : ℝ)) - γ) * (N : ℝ) ^ γ
  have hsum_le : (∑ _x ∈ ℐ.attach, val) ≤
      ∑ Imem ∈ ℐ.attach,
        ((cofactorSet Imem.1 (Finset.mem_powersetCard.mp Imem.2).2 T r).card : ℝ) := by
    rw [Finset.sum_const, hℐ_card, nsmul_eq_mul]
    have hcancel : (Nat.choose n ℓ : ℝ) * val =
        (2 : ℝ) ^ ((ℓ : ℝ) / (2 * (n : ℝ)) - γ) * (N : ℝ) ^ γ := by
      dsimp only [val]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hch_real_ne, one_mul]
    rw [hcancel]
    exact hc0_le_AZ.trans hAZ_sum
  obtain ⟨⟨I, hImem⟩, _, hI_ge⟩ := Finset.exists_le_of_sum_le hℐ_ne hsum_le
  exact ⟨I, (Finset.mem_powersetCard.mp hImem).2, hI_ge⟩

/-- For a fixed `(n - k)`-subset `I ⊆ Fin n`, each `u ∈ cofactorSet I hI T r` contributes a
`k`-dimensional lattice face of cardinality at least `L ^ k` inside `B`, and these faces are
pairwise disjoint across distinct `u`. -/
private lemma card_cofactorSet_mul_pow_le_card {n k : ℕ} (hkn : k < n) (I : Finset (Fin n))
    (hI : I.card = n - k) {B T : Finset (Fin n → ℤ)} {r : (Fin n → ℤ) → ℕ} {L : ℝ}
    (hL0 : 0 ≤ L) (hrL : ∀ x ∈ T, L ≤ (r x : ℝ))
    (hB : ∀ x ∈ T, discreteCubeSkeleton k x (r x) ⊆ B) :
    ((cofactorSet I hI T r).card : ℝ) * L ^ k ≤ (B.card : ℝ) := by
  classical
  set A₀ := cofactorSet I hI T r
  let xc : (Fin (n - k) → ℤ) → (Fin n → ℤ) :=
    fun u ↦ if hu : u ∈ A₀ then (mem_cofactorSet.mp hu).choose else 0
  let Q : (Fin (n - k) → ℤ) → Finset (Fin n → ℤ) := fun u ↦
    Fintype.piFinset fun j : Fin n ↦
      if hj : j ∈ I then {u ((I.orderIsoOfFin hI).symm ⟨j, hj⟩)}
      else Finset.Icc (xc u j - (r (xc u) : ℤ)) (xc u j + (r (xc u) : ℤ))
  have hproj : ∀ (u : Fin (n - k) → ℤ) {y : Fin n → ℤ}, y ∈ Q u → coordProj I hI y = u := by
    intro u y hy
    rw [Fintype.mem_piFinset] at hy
    ext m
    rw [coordProj_apply]
    let j : Fin n := I.orderEmbOfFin hI m
    have hj : j ∈ I := I.orderEmbOfFin_mem hI m
    have hyj := hy j
    simp only [hj, ↓reduceDIte, Finset.mem_singleton] at hyj
    have hsymm : (I.orderIsoOfFin hI).symm ⟨j, hj⟩ = m := by
      apply (I.orderIsoOfFin hI).injective
      rw [OrderIso.apply_symm_apply]
      rfl
    exact hyj.trans (congrArg u hsymm)
  have hdisj : Set.PairwiseDisjoint (A₀ : Set (Fin (n - k) → ℤ)) Q :=
    fun u₁ _ u₂ _ hne ↦
      Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ((hproj u₁ hy₁).symm.trans (hproj u₂ hy₂))
  have hsub : ∀ u ∈ A₀, Q u ⊆ B := by
    intro u hu
    have hxc_spec : xc u ∈ T ∧ ∃ σ : Fin (n - k) → ℤ,
        (∀ m, σ m = -1 ∨ σ m = 1) ∧ coordProj I hI (xc u) + (r (xc u) : ℤ) • σ = u := by
      simp only [xc, hu, ↓reduceDIte]
      exact (mem_cofactorSet.mp hu).choose_spec
    obtain ⟨hxT, σ, hσ, hu_eq⟩ := hxc_spec
    refine Finset.Subset.trans (fun y hy ↦ ?_) (hB (xc u) hxT)
    refine mem_discreteCubeSkeleton.mpr ⟨Iᶜ, ?_, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hI]
      omega
    · intro j hj_compl
      have hj : j ∉ I := Finset.mem_compl.mp hj_compl
      have hyj := (Fintype.mem_piFinset.mp hy) j
      simp only [hj, ↓reduceDIte, Finset.mem_Icc] at hyj
      rw [abs_le]
      omega
    · intro i hi_compl
      have hi : i ∈ I := by
        by_contra h
        exact hi_compl (Finset.mem_compl.mpr h)
      let m : Fin (n - k) := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
      have hm : I.orderEmbOfFin hI m = i := by
        change ((I.orderIsoOfFin hI) m).1 = i
        simp [m]
      have hyi : y i = u m := by
        rw [← hproj u hy, coordProj_apply, hm]
      have humeq := congr_fun hu_eq.symm m
      simp only [Pi.add_apply, Pi.smul_apply, coordProj_apply, hm, smul_eq_mul] at humeq
      have hdiff : y i - xc u i = (r (xc u) : ℤ) * σ m := by linarith
      rw [hdiff]
      rcases hσ m with h | h <;> simp [h, abs_of_nonneg (Int.natCast_nonneg _)]
  have hcard : ∀ u ∈ A₀, L ^ k ≤ ((Q u).card : ℝ) := by
    intro u hu
    have hxT : xc u ∈ T := by
      simp only [xc, hu, ↓reduceDIte]
      exact (mem_cofactorSet.mp hu).choose_spec.1
    have hQu_card : (Q u).card = (2 * r (xc u) + 1) ^ k := by
      rw [Fintype.card_piFinset]
      have hfac : ∀ j : Fin n,
          (if hj : j ∈ I then ({u ((I.orderIsoOfFin hI).symm ⟨j, hj⟩)} : Finset ℤ)
            else Finset.Icc (xc u j - (r (xc u) : ℤ)) (xc u j + (r (xc u) : ℤ))).card =
            if j ∈ I then 1 else 2 * r (xc u) + 1 := fun j ↦ by
        split_ifs with hj
        · exact Finset.card_singleton _
        · rw [Int.card_Icc]; omega
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      have hflt : (Finset.univ.filter fun j : Fin n ↦ j ∉ I) = Iᶜ := by
        ext j
        simp
      rw [hflt, Finset.card_compl, Fintype.card_fin, hI]
      congr 1
      omega
    have hL_le : L ≤ (2 * r (xc u) + 1 : ℝ) :=
      (hrL (xc u) hxT).trans (by linarith [Int.natCast_nonneg (r (xc u))])
    calc
      L ^ k ≤ (2 * r (xc u) + 1 : ℝ) ^ k := pow_le_pow_left₀ hL0 hL_le k
      _ = ((Q u).card : ℝ) := by rw [hQu_card]; push_cast; rfl
  have hbiU_sub : A₀.biUnion Q ⊆ B := Finset.biUnion_subset.mpr hsub
  have hbiU_card : (A₀.biUnion Q).card = ∑ u ∈ A₀, (Q u).card := Finset.card_biUnion hdisj
  calc
    (A₀.card : ℝ) * L ^ k
      = ∑ _u ∈ A₀, L ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ A₀, ((Q u).card : ℝ) := Finset.sum_le_sum hcard
    _ = ((A₀.biUnion Q).card : ℝ) := by exact_mod_cast hbiU_card.symm
    _ ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hbiU_sub

/-! ### Small-radius branch: lattice cell partition and bounded overlap -/

/-- Lattice cell index `x ↦ (⌊x_i / h⌋)_{i}` in `ℤ^n` via Euclidean integer division by `h`. -/
private def cellIdx {n : ℕ} (h : ℕ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ x i / (h : ℤ)

private lemma mul_ediv_le_and_lt_add (z : ℤ) {H : ℤ} (hH : 0 < H) :
    H * (z / H) ≤ z ∧ z < H * (z / H) + H := by
  have h1 := Int.mul_ediv_add_emod z H
  have h2 := Int.emod_nonneg z hH.ne'
  have h3 := Int.emod_lt_of_pos z hH
  omega

/-- Each cell `P_m = h m + {0, ..., h - 1}^n` contains at most `h ^ n` points of `T`. -/
private lemma card_filter_cellIdx_le {n h : ℕ} (hh : 1 ≤ h) (T : Finset (Fin n → ℤ))
    (m : Fin n → ℤ) :
    (T.filter fun x ↦ cellIdx h x = m).card ≤ h ^ n := by
  have hH : (0 : ℤ) < (h : ℤ) := by omega
  let cell : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun i : Fin n ↦ Finset.Ico ((h : ℤ) * m i) ((h : ℤ) * m i + (h : ℤ))
  have hsub : T.filter (fun x ↦ cellIdx h x = m) ⊆ cell := by
    intro x hx
    obtain ⟨_, hxm⟩ := Finset.mem_filter.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    have hmi : x i / (h : ℤ) = m i := congr_fun hxm i
    obtain ⟨hle, hlt⟩ := mul_ediv_le_and_lt_add (x i) hH
    rw [hmi] at hle hlt
    exact Finset.mem_Ico.mpr ⟨hle, hlt⟩
  have hcell_card : cell.card = h ^ n := by
    rw [Fintype.card_piFinset]
    have hfac : ∀ i : Fin n,
        (Finset.Ico ((h : ℤ) * m i) ((h : ℤ) * m i + (h : ℤ))).card = h := fun i ↦ by
      rw [Int.card_Ico]
      omega
    simp [hfac]
  exact (Finset.card_le_card hsub).trans_eq hcell_card

private lemma ediv_sub_one_le_and_le_add_one {a b H : ℤ} (hH : 1 ≤ H) (hab : |b - a| ≤ H - 1) :
    b / H - 1 ≤ a / H ∧ a / H ≤ b / H + 1 := by
  have hH_pos : 0 < H := by omega
  obtain ⟨ha_lo, ha_hi⟩ := mul_ediv_le_and_lt_add a hH_pos
  obtain ⟨hb_lo, hb_hi⟩ := mul_ediv_le_and_lt_add b hH_pos
  rw [abs_le] at hab
  constructor
  · by_contra hlt
    have h2 : 2 ≤ b / H - a / H := by omega
    have hmul : H * 2 ≤ H * (b / H - a / H) := mul_le_mul_of_nonneg_left h2 hH_pos.le
    linarith
  · by_contra hgt
    have h2 : 2 ≤ a / H - b / H := by omega
    have hmul : H * 2 ≤ H * (a / H - b / H) := mul_le_mul_of_nonneg_left h2 hH_pos.le
    linarith

/-- If every center `x ∈ T` has radius `r x < h` and skeleton inside `B`, then any point `y ∈ B`
belongs to the skeleton union `Y_m` of at most `3 ^ n` cells `m`, so `∑_m |Y_m| ≤ 3 ^ n |B|`. -/
private lemma sum_card_cell_skeleton_le {n k h : ℕ} (hh : 1 ≤ h) {B T : Finset (Fin n → ℤ)}
    {r : (Fin n → ℤ) → ℕ} (hr_lt : ∀ x ∈ T, r x < h)
    (hB : ∀ x ∈ T, discreteCubeSkeleton k x (r x) ⊆ B) :
    ∑ m ∈ T.image (cellIdx h),
      ((T.filter fun x ↦ cellIdx h x = m).biUnion fun x ↦ discreteCubeSkeleton k x (r x)).card ≤
        3 ^ n * B.card := by
  classical
  set active := T.image (cellIdx h)
  let Y : (Fin n → ℤ) → Finset (Fin n → ℤ) :=
    fun m ↦ (T.filter fun x ↦ cellIdx h x = m).biUnion fun x ↦ discreteCubeSkeleton k x (r x)
  have hY_sub : ∀ m ∈ active, Y m ⊆ B := fun m _ ↦
    Finset.biUnion_subset.mpr fun x hx ↦ hB x (Finset.mem_filter.mp hx).1
  have hY_card : ∀ m ∈ active, (Y m).card = ∑ y ∈ B, if y ∈ Y m then 1 else 0 := by
    intro m hm
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun hy ↦ ⟨hY_sub m hm hy, hy⟩, fun h ↦ h.2⟩
  have hoverlap : ∀ y ∈ B, (active.filter fun m ↦ y ∈ Y m).card ≤ 3 ^ n := by
    intro y _
    let nbrhd : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun i : Fin n ↦ Finset.Icc (cellIdx h y i - 1) (cellIdx h y i + 1)
    have hsub_nbr : active.filter (fun m ↦ y ∈ Y m) ⊆ nbrhd := by
      intro m hm
      obtain ⟨_, hyY⟩ := Finset.mem_filter.mp hm
      obtain ⟨x, hxSm, hy_skel⟩ := Finset.mem_biUnion.mp hyY
      obtain ⟨hxT, hxm⟩ := Finset.mem_filter.mp hxSm
      rw [Fintype.mem_piFinset]
      intro i
      have hdist : |y i - x i| ≤ (h : ℤ) - 1 := by
        have h1 := abs_sub_le_of_mem_discreteCubeSkeleton hy_skel i
        have h2 : r x < h := hr_lt x hxT
        omega
      have hbounds := ediv_sub_one_le_and_le_add_one (by omega : (1 : ℤ) ≤ (h : ℤ)) hdist
      have hmi : x i / (h : ℤ) = m i := congr_fun hxm i
      rw [hmi] at hbounds
      exact Finset.mem_Icc.mpr hbounds
    have hnbr_card : nbrhd.card = 3 ^ n := by
      rw [Fintype.card_piFinset]
      have hfac : ∀ i : Fin n,
          (Finset.Icc (cellIdx h y i - 1) (cellIdx h y i + 1)).card = 3 := fun i ↦ by
        rw [Int.card_Icc]
        omega
      simp [hfac]
    exact (Finset.card_le_card hsub_nbr).trans_eq hnbr_card
  calc
    ∑ m ∈ active, (Y m).card
      = ∑ m ∈ active, ∑ y ∈ B, (if y ∈ Y m then 1 else 0) := Finset.sum_congr rfl hY_card
    _ = ∑ y ∈ B, ∑ m ∈ active, (if y ∈ Y m then 1 else 0) := Finset.sum_comm
    _ = ∑ y ∈ B, (active.filter fun m ↦ y ∈ Y m).card := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.card_filter]
    _ ≤ ∑ _y ∈ B, 3 ^ n := Finset.sum_le_sum hoverlap
    _ = 3 ^ n * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Strong induction and public lower-bound theorems -/

/-- Core strong-induction step for nonempty center sets (`1 ≤ N`). -/
private theorem exists_pos_const_skeleton_card_lower_of_card_pos {n k : ℕ} (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
      S.card = N → (∀ x ∈ S, 1 ≤ r x) → (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) →
        c * (N : ℝ) ^ skeletonExponent n k ≤ (B.card : ℝ) := by
  classical
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set β : ℝ := skeletonExponent n k
  set γ : ℝ := cofactorExponent n k
  have hβ_pos : 0 < β := skeletonExponent_pos hkn
  have hβ_lt_one : β < 1 := skeletonExponent_lt_one hkn
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hβ_eq : β = γ + (k : ℝ) / (n : ℝ) := skeletonExponent_eq_cofactorExponent_add hkn
  obtain ⟨a, ha_pos, _, hρ_pos, hρ_lt_one, hρ_eq⟩ := exists_contraction_params hn hβ_lt_one
  set ρ : ℝ := (2 * a) ^ n
  let c₀ : ℝ := (2 : ℝ) ^ (((n - k : ℕ) : ℝ) / (2 * (n : ℝ)) - γ)
  let c₁ : ℝ := (Nat.choose n (n - k) : ℝ)⁻¹ * c₀
  let c : ℝ := min (a ^ ((n : ℝ) * β)) (c₁ * a ^ k)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hc₁_pos : 0 < c₁ :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le n k)))) hc₀_pos
  have hc_pos : 0 < c :=
    lt_min (Real.rpow_pos_of_pos ha_pos _) (mul_pos hc₁_pos (pow_pos ha_pos k))
  have hc_le_base : c ≤ a ^ ((n : ℝ) * β) := min_le_left _ _
  have hc_le_large : c ≤ c₁ * a ^ k := min_le_right _ _
  refine ⟨c, hc_pos, fun N ↦ ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN B S r hScard hr hB
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let L : ℝ := a * (N : ℝ) ^ (1 / (n : ℝ))
    have hL_pos : 0 < L := mul_pos ha_pos (Real.rpow_pos_of_pos hN_pos _)
    by_cases hL : L < 1
    · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨y, hy⟩ := discreteCubeSkeleton_nonempty hkn.le x (r x)
      have hB_one : (1 : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨y, hB x hxS hy⟩
      have hLnβ_le : L ^ ((n : ℝ) * β) ≤ 1 := by
        calc
          L ^ ((n : ℝ) * β) ≤ (1 : ℝ) ^ ((n : ℝ) * β) :=
            Real.rpow_le_rpow hL_pos.le hL.le (mul_nonneg hn_pos.le hβ_pos.le)
          _ = 1 := Real.one_rpow _
      have hLnβ_eq : L ^ ((n : ℝ) * β) = a ^ ((n : ℝ) * β) * (N : ℝ) ^ β := by
        dsimp only [L]
        rw [Real.mul_rpow ha_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
        congr 2
        field_simp [hn_pos.ne']
      calc
        c * (N : ℝ) ^ β
          ≤ a ^ ((n : ℝ) * β) * (N : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right hc_le_base (Real.rpow_nonneg hN_pos.le _)
        _ = L ^ ((n : ℝ) * β) := hLnβ_eq.symm
        _ ≤ 1 := hLnβ_le
        _ ≤ (B.card : ℝ) := hB_one
    · have hL_ge : 1 ≤ L := le_of_not_gt hL
      let S_L : Finset (Fin n → ℤ) := S.filter fun x ↦ L ≤ (r x : ℝ)
      let S_s : Finset (Fin n → ℤ) := S.filter fun x ↦ (r x : ℝ) < L
      have hpart : S_L.card + S_s.card = N := by
        have hnot : (S.filter fun x ↦ ¬ L ≤ (r x : ℝ)) = S_s := by
          ext x
          simp [S_s]
        rw [← hnot, Finset.card_filter_add_card_filter_not, hScard]
      have hhalf : (N : ℝ) / 2 ≤ (S_L.card : ℝ) ∨ (N : ℝ) / 2 ≤ (S_s.card : ℝ) := by
        have hpart_real : (S_L.card : ℝ) + (S_s.card : ℝ) = (N : ℝ) := by exact_mod_cast hpart
        by_contra h
        push Not at h
        linarith
      rcases hhalf with hSL | hSs
      · have hr_SL : ∀ x ∈ S_L, 1 ≤ r x := fun x hx ↦ hr x (Finset.mem_filter.mp hx).1
        have hB_SL : ∀ x ∈ S_L, discreteCubeSkeleton k x (r x) ⊆ B :=
          fun x hx ↦ hB x (Finset.mem_filter.mp hx).1
        have hrL_SL : ∀ x ∈ S_L, L ≤ (r x : ℝ) := fun x hx ↦ (Finset.mem_filter.mp hx).2
        obtain ⟨I, hI, hAI_ge⟩ := exists_card_cofactorSet_ge hkn hr_SL hSL
        have hfaces := card_cofactorSet_mul_pow_le_card hkn I hI hL_pos.le hrL_SL hB_SL
        have hLk : L ^ k = a ^ k * (N : ℝ) ^ ((k : ℝ) / (n : ℝ)) := by
          dsimp only [L]
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (n : ℝ))) k,
            ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div]
        calc
          c * (N : ℝ) ^ β
            ≤ c₁ * a ^ k * (N : ℝ) ^ β :=
              mul_le_mul_of_nonneg_right hc_le_large (Real.rpow_nonneg hN_pos.le _)
          _ = c₁ * (N : ℝ) ^ γ * (a ^ k * (N : ℝ) ^ ((k : ℝ) / (n : ℝ))) := by
              rw [hβ_eq, Real.rpow_add hN_pos]
              ring
          _ = c₁ * (N : ℝ) ^ γ * L ^ k := by rw [← hLk]
          _ ≤ ((cofactorSet I hI S_L r).card : ℝ) * L ^ k :=
              mul_le_mul_of_nonneg_right hAI_ge (pow_nonneg hL_pos.le k)
          _ ≤ (B.card : ℝ) := hfaces
      · let h : ℕ := ⌈L⌉₊
        have hh_pos : 1 ≤ h := Nat.ceil_pos.mpr hL_pos
        have hL_le_h : L ≤ (h : ℝ) := Nat.le_ceil L
        have hh_le_2L : (h : ℝ) ≤ 2 * L := by
          have hlt := Nat.ceil_lt_add_one hL_pos.le
          linarith
        have h2Ln : (2 * L) ^ n = ρ * (N : ℝ) := by
          have h2L : 2 * L = (2 * a) * (N : ℝ) ^ (1 / (n : ℝ)) := by dsimp [L]; ring
          rw [h2L, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (n : ℝ))) n,
            ← Real.rpow_mul hN_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
        let active : Finset (Fin n → ℤ) := S_s.image (cellIdx h)
        let S_cell : (Fin n → ℤ) → Finset (Fin n → ℤ) :=
          fun m ↦ S_s.filter fun x ↦ cellIdx h x = m
        let Y_cell : (Fin n → ℤ) → Finset (Fin n → ℤ) :=
          fun m ↦ (S_cell m).biUnion fun x ↦ discreteCubeSkeleton k x (r x)
        have hSm_le_ρN : ∀ m : Fin n → ℤ, ((S_cell m).card : ℝ) ≤ ρ * (N : ℝ) := fun m ↦ by
          have h1 : ((S_cell m).card : ℝ) ≤ (h : ℝ) ^ n := by
            exact_mod_cast card_filter_cellIdx_le hh_pos S_s m
          have h2 : (h : ℝ) ^ n ≤ (2 * L) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le_2L n
          exact h1.trans (h2.trans_eq h2Ln)
        have hSm_lt_N : ∀ m : Fin n → ℤ, (S_cell m).card < N := fun m ↦ by
          have hlt_real : ((S_cell m).card : ℝ) < (N : ℝ) :=
            (hSm_le_ρN m).trans_lt (by nlinarith)
          exact Nat.cast_lt.mp hlt_real
        have hSm_pos : ∀ m ∈ active, 1 ≤ (S_cell m).card := fun m hm ↦ by
          obtain ⟨x, hxSs, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxSs, rfl⟩⟩
        have hYm_ih : ∀ m ∈ active, c * ((S_cell m).card : ℝ) ^ β ≤ ((Y_cell m).card : ℝ) := by
          intro m hm
          refine ih (S_cell m).card (hSm_lt_N m) (hSm_pos m hm) (Y_cell m) (S_cell m) r rfl
            (fun x hx ↦ hr x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
            (fun x hx ↦
              Finset.subset_biUnion_of_mem (fun z ↦ discreteCubeSkeleton k z (r z)) hx)
        have hr_lt_h : ∀ x ∈ S_s, r x < h := fun x hx ↦ by
          have hrx_lt_L : (r x : ℝ) < L := (Finset.mem_filter.mp hx).2
          exact Nat.cast_lt.mp (hrx_lt_L.trans_le hL_le_h)
        have hB_Ss : ∀ x ∈ S_s, discreteCubeSkeleton k x (r x) ⊆ B :=
          fun x hx ↦ hB x (Finset.mem_filter.mp hx).1
        have hsum_Ym : ∑ m ∈ active, ((Y_cell m).card : ℝ) ≤ (3 : ℝ) ^ n * (B.card : ℝ) := by
          exact_mod_cast sum_card_cell_skeleton_le hh_pos hr_lt_h hB_Ss
        have hc_sum_le :
            c * ∑ m ∈ active, ((S_cell m).card : ℝ) ^ β ≤ (3 : ℝ) ^ n * (B.card : ℝ) := by
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum hYm_ih).trans hsum_Ym
        have hfib_sum : ∑ m ∈ active, ((S_cell m).card : ℝ) = (S_s.card : ℝ) := by
          exact_mod_cast (Finset.card_eq_sum_card_fiberwise
            (f := cellIdx h) (fun x hx ↦ Finset.mem_image_of_mem (cellIdx h) hx)).symm
        have hterm_le : ∀ m ∈ active,
            ((S_cell m).card : ℝ) ≤
              ((S_cell m).card : ℝ) ^ β * (ρ * (N : ℝ)) ^ (1 - β) := by
          intro m hm
          have hm_pos : (0 : ℝ) < ((S_cell m).card : ℝ) := Nat.cast_pos.mpr (hSm_pos m hm)
          have hpow1β : ((S_cell m).card : ℝ) ^ (1 - β) ≤ (ρ * (N : ℝ)) ^ (1 - β) :=
            Real.rpow_le_rpow hm_pos.le (hSm_le_ρN m) h1β_pos.le
          calc
            ((S_cell m).card : ℝ)
              = ((S_cell m).card : ℝ) ^ (β + (1 - β)) := by simp
            _ = ((S_cell m).card : ℝ) ^ β * ((S_cell m).card : ℝ) ^ (1 - β) :=
              Real.rpow_add hm_pos β (1 - β)
            _ ≤ ((S_cell m).card : ℝ) ^ β * (ρ * (N : ℝ)) ^ (1 - β) :=
              mul_le_mul_of_nonneg_left hpow1β (Real.rpow_nonneg hm_pos.le _)
        have hN2_le :
            (N : ℝ) / 2 ≤
              (∑ m ∈ active, ((S_cell m).card : ℝ) ^ β) * (ρ * (N : ℝ)) ^ (1 - β) := by
          calc
            (N : ℝ) / 2 ≤ (S_s.card : ℝ) := hSs
            _ = ∑ m ∈ active, ((S_cell m).card : ℝ) := hfib_sum.symm
            _ ≤ ∑ m ∈ active, ((S_cell m).card : ℝ) ^ β * (ρ * (N : ℝ)) ^ (1 - β) :=
              Finset.sum_le_sum hterm_le
            _ = (∑ m ∈ active, ((S_cell m).card : ℝ) ^ β) * (ρ * (N : ℝ)) ^ (1 - β) := by
              rw [← Finset.sum_mul]
        have hρN_nn : 0 ≤ (ρ * (N : ℝ)) ^ (1 - β) :=
          Real.rpow_nonneg (mul_nonneg hρ_pos.le hN_pos.le) _
        have hmul_N :
            (c * (N : ℝ) ^ β) * (N : ℝ) ^ (1 - β) ≤ (B.card : ℝ) * (N : ℝ) ^ (1 - β) := by
          calc
            (c * (N : ℝ) ^ β) * (N : ℝ) ^ (1 - β)
              = c * ((N : ℝ) ^ β * (N : ℝ) ^ (1 - β)) := by ring
            _ = c * (N : ℝ) := by rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
            _ = 2 * c * ((N : ℝ) / 2) := by ring
            _ ≤ 2 * c *
                  ((∑ m ∈ active, ((S_cell m).card : ℝ) ^ β) * (ρ * (N : ℝ)) ^ (1 - β)) :=
              mul_le_mul_of_nonneg_left hN2_le (by positivity)
            _ = 2 * (c * ∑ m ∈ active, ((S_cell m).card : ℝ) ^ β) * (ρ * (N : ℝ)) ^ (1 - β) := by
              ring
            _ ≤ 2 * ((3 : ℝ) ^ n * (B.card : ℝ)) * (ρ * (N : ℝ)) ^ (1 - β) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc_sum_le (by norm_num)) hρN_nn
            _ = (2 * (3 : ℝ) ^ n * ρ ^ (1 - β)) * (B.card : ℝ) * (N : ℝ) ^ (1 - β) := by
              rw [Real.mul_rpow hρ_pos.le hN_pos.le]
              ring
            _ = (B.card : ℝ) * (N : ℝ) ^ (1 - β) := by rw [hρ_eq, one_mul]
        exact le_of_mul_le_mul_right hmul_N (Real.rpow_pos_of_pos hN_pos _)

/-- **Endpoint lower bound for discrete cube skeleta**: for fixed integers `0 ≤ k < n`, there exists
a positive constant `c > 0` such that whenever `B, S ⊆ ℤⁿ` are finite sets and `r : (Fin n → ℤ) → ℕ`
assigns positive integer half-sides `1 ≤ r x` with `discreteCubeSkeleton k x (r x) ⊆ B` for every
`x ∈ S`, one has `c * |S| ^ skeletonExponent n k ≤ |B|`. -/
theorem exists_pos_const_skeleton_card_lower {n k : ℕ} (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B S : Finset (Fin n → ℤ)) (r : (Fin n → ℤ) → ℕ),
      (∀ x ∈ S, 1 ≤ r x) → (∀ x ∈ S, discreteCubeSkeleton k x (r x) ⊆ B) →
        c * (S.card : ℝ) ^ skeletonExponent n k ≤ (B.card : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_skeleton_card_lower_of_card_pos hkn
  refine ⟨c, hc_pos, fun B S r hr hB ↦ ?_⟩
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.zero_rpow (skeletonExponent_pos hkn).ne', mul_zero]
    exact Nat.cast_nonneg B.card
  · exact hc S.card hpos B S r rfl hr hB

/-- Existential-radius formulation of the endpoint lower bound: for `0 ≤ k < n`, there exists
`c > 0` such that if every `x ∈ S` admits a positive integer radius `1 ≤ r` with
`discreteCubeSkeleton k x r ⊆ B`, then `c * |S| ^ skeletonExponent n k ≤ |B|`. -/
theorem exists_pos_const_skeleton_card_lower_exists_radius {n k : ℕ} (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ B S : Finset (Fin n → ℤ),
      (∀ x ∈ S, ∃ r : ℕ, 1 ≤ r ∧ discreteCubeSkeleton k x r ⊆ B) →
        c * (S.card : ℝ) ^ skeletonExponent n k ≤ (B.card : ℝ) := by
  classical
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_skeleton_card_lower hkn
  refine ⟨c, hc_pos, fun B S hBS ↦ ?_⟩
  let r : (Fin n → ℤ) → ℕ := fun x ↦ if hx : x ∈ S then (hBS x hx).choose else 1
  refine hc B S r (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [r, hx, ↓reduceDIte]
    exact (hBS x hx).choose_spec.1
  · simp only [r, hx, ↓reduceDIte]
    exact (hBS x hx).choose_spec.2

/-- Lower bound on the extremal carrier cardinality `minSkeletonCard n k N`: for `0 ≤ k < n`, there
exists `c > 0` such that `c * N ^ skeletonExponent n k ≤ minSkeletonCard n k N` for every positive
integer `1 ≤ N`. -/
theorem exists_pos_const_minSkeletonCard_lower {n k : ℕ} (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ skeletonExponent n k ≤ (minSkeletonCard n k N : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_const_skeleton_card_lower_of_card_pos hkn
  refine ⟨c, hc_pos, fun N hN ↦ ?_⟩
  obtain ⟨B, S, r, hScard, hr, hB, hBcard⟩ :=
    exists_admissible_eq_minSkeletonCard (by omega : 1 ≤ n) k N
  rw [← hBcard]
  exact hc N hN B S r hScard hr hB

end Papers.arxiv_2607_15502
