module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.CompressedOracleOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed-Oracle Indistinguishability Coupling (`Ω(m^{1/3})`)

This module proves the self-contained compressed-oracle indistinguishability theorem
`compressed_oracle_indistinguishability`, comparing:
- the i.i.d. uniform distribution `𝒴` over `(g, b) : (Fin L → ZMod m) × (Fin L → Bool)`, and
- the random-Boolean-function-of-`g` distribution `𝒩` given by `(g, x ∘ g)` for uniform
  `(g, x) : (Fin L → ZMod m) × (ZMod m → Bool)`.

For any `T`-query quantum oracle circuit `C` over `(ZMod m × Bool) × Fin L`, we prove
`|𝔼_𝒴[C.acceptProb acc (addOracle g b)] - 𝔼_𝒩[C.acceptProb acc (addOracle g (x ∘ g))]|
  ≤ 16 * T * √(T / m)`.

## Proof outline
1. Restrict to the collision-free database subspace `IsCF D Db`, mapped bijectively onto
   `IsCFN D Dx` via `pushDb` / `pullDb`, yielding the partial isometry `embedCF`.
2. Using unitarity of Zhandry's standard decomposition `stdDecomp m`, prove two single-step
   bounds on any state `χ` supported on `IsCF ∧ (suppDb D).card ≤ t`:
   - `‖oracleY χ - projCF (oracleY χ)‖ ≤ 4 * √((t + 1) / m) * ‖χ‖`, and
   - `‖oracleN (embedCF χ) - embedCF (projCF (oracleY χ))‖ ≤ 4 * √((t + 1) / m) * ‖χ‖`.
3. Telescope along the truncated hybrid `χ_0 = |Ψ_0^Y⟩`,
   `χ_{t+1} = projCF (oracleY ((V_t ⊗ I) χ_t))`
   and combine with `exists_phase_circuit_eq`, `norm_sq_acc_runCompressedY`, and
   `norm_sq_acc_runCompressedN`.
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum
open scoped BigOperators ComplexConjugate

/-! ### Collision-Free Subspace, Bijection `pushDb`/`pullDb`, `projCF`, and `embedCF` -/

/-- Set of database indices `i : Fin L` where `D i` is populated (`isSome`). -/
@[expose] def suppDb {m L : ℕ} (D : Fin L → Option (ZMod m)) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L ↦ (D i).isSome

theorem mem_suppDb_iff {m L : ℕ} {D : Fin L → Option (ZMod m)} {i : Fin L} :
    i ∈ suppDb D ↔ (D i).isSome := by
  simp [suppDb]

theorem suppDb_none {m L : ℕ} :
    suppDb (fun _ : Fin L ↦ (none : Option (ZMod m))) = ∅ := by
  simp [suppDb]

/-- Injectivity of `D : Fin L → Option (ZMod m)` on populated entries (no value collisions). -/
@[expose] def InjD {m L : ℕ} (D : Fin L → Option (ZMod m)) : Prop :=
  ∀ i j : Fin L, ∀ y : ZMod m, D i = some y → D j = some y → i = j

/-- Collision-free subspace predicate for the YES compressed database `(D, Db)`. -/
@[expose] def IsCF {m L : ℕ} (D : Fin L → Option (ZMod m)) (Db : Fin L → Bool) : Prop :=
  (∀ i : Fin L, D i = none → Db i = false) ∧ InjD D

/-- Collision-free subspace predicate for the NO compressed database `(D, Dx)`. -/
@[expose] def IsCFN {m L : ℕ} (D : Fin L → Option (ZMod m)) (Dx : ZMod m → Bool) : Prop :=
  InjD D ∧ ∀ y : ZMod m, Dx y = true → ∃ i : Fin L, D i = some y

theorem isCFN_iff {m L : ℕ} {D : Fin L → Option (ZMod m)} {Dx : ZMod m → Bool} :
    IsCFN D Dx ↔ InjD D ∧ ∀ y : ZMod m, Dx y = true → ∃ i : Fin L, D i = some y :=
  Iff.rfl

/-- Push `Db : Fin L → Bool` forward along `D` to a boolean table on `ZMod m`. -/
@[expose] def pushDb {m L : ℕ} [DecidableEq (ZMod m)]
    (D : Fin L → Option (ZMod m)) (Db : Fin L → Bool) : ZMod m → Bool :=
  fun y ↦ decide (∃ i : Fin L, D i = some y ∧ Db i = true)

/-- Pull `Dx : ZMod m → Bool` back along `D` to a boolean table on `Fin L`. -/
@[expose] def pullDb {m L : ℕ} (D : Fin L → Option (ZMod m)) (Dx : ZMod m → Bool) : Fin L → Bool :=
  fun i ↦ match D i with | none => false | some y => Dx y

theorem pullDb_apply {m L : ℕ} (D : Fin L → Option (ZMod m)) (Dx : ZMod m → Bool) (i : Fin L) :
    pullDb D Dx i = match D i with | none => false | some y => Dx y :=
  rfl

theorem isCFN_pushDb {m L : ℕ} [DecidableEq (ZMod m)]
    {D : Fin L → Option (ZMod m)} {Db : Fin L → Bool} (h : IsCF D Db) :
    IsCFN D (pushDb D Db) := by
  refine ⟨h.2, fun y hy ↦ ?_⟩
  simp only [pushDb, decide_eq_true_eq] at hy
  rcases hy with ⟨i, hi, _⟩
  exact ⟨i, hi⟩

theorem isCF_pullDb {m L : ℕ} {D : Fin L → Option (ZMod m)} {Dx : ZMod m → Bool}
    (h : IsCFN D Dx) : IsCF D (pullDb D Dx) := by
  refine ⟨fun i hi ↦ ?_, h.1⟩
  simp [pullDb, hi]

theorem pullDb_pushDb {m L : ℕ} [DecidableEq (ZMod m)]
    {D : Fin L → Option (ZMod m)} {Db : Fin L → Bool} (h : IsCF D Db) :
    pullDb D (pushDb D Db) = Db := by
  funext i
  cases hDi : D i with
  | none => simp only [pullDb, hDi]; exact (h.1 i hDi).symm
  | some y =>
    simp only [pullDb, hDi, pushDb]
    cases hbi : Db i
    · rw [decide_eq_false_iff_not]
      rintro ⟨j, hj, hbj⟩
      have hji : j = i := h.2 j i y hj hDi
      subst hji; simp [hbi] at hbj
    · rw [decide_eq_true_eq]
      exact ⟨i, hDi, hbi⟩

theorem pushDb_pullDb {m L : ℕ} [DecidableEq (ZMod m)]
    {D : Fin L → Option (ZMod m)} {Dx : ZMod m → Bool} (h : IsCFN D Dx) :
    pushDb D (pullDb D Dx) = Dx := by
  funext y
  simp only [pushDb]
  cases hxy : Dx y
  · rw [decide_eq_false_iff_not]
    rintro ⟨i, hi, hpi⟩
    simp [pullDb, hi, hxy] at hpi
  · rw [decide_eq_true_eq]
    rcases h.2 y hxy with ⟨i, hi⟩
    exact ⟨i, hi, by simp [pullDb, hi, hxy]⟩

/-- Orthogonal projection onto the collision-free subspace `IsCF` of the YES state space. -/
noncomputable def projCF {m L : ℕ} {W : Type*}
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))) := by
  classical
  exact WithLp.toLp 2 fun ⟨s, D, Db⟩ ↦ if IsCF D Db then ψ.ofLp (s, D, Db) else 0

/-- Partial isometry embedding the collision-free YES subspace into the NO state space. -/
noncomputable def embedCF {m L : ℕ} {W : Type*}
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (ZMod m → Bool))) := by
  classical
  exact WithLp.toLp 2 fun ⟨s, D, Dx⟩ ↦ if IsCFN D Dx then ψ.ofLp (s, D, pullDb D Dx) else 0

theorem projCF_apply {m L : ℕ} {W : Type*}
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))))
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W)
    (D : Fin L → Option (ZMod m)) (Db : Fin L → Bool) :
    (projCF ψ).ofLp (s, D, Db) = by
      classical exact if IsCF D Db then ψ.ofLp (s, D, Db) else 0 := by rfl

theorem embedCF_apply {m L : ℕ} {W : Type*}
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool))))
    (s : ((ZMod m × Bool) × Fin L) × OracleMode × W)
    (D : Fin L → Option (ZMod m)) (Dx : ZMod m → Bool) :
    (embedCF ψ).ofLp (s, D, Dx) = by
      classical exact if IsCFN D Dx then ψ.ofLp (s, D, pullDb D Dx) else 0 := by rfl

theorem norm_projCF_le {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    ‖projCF ψ‖ ≤ ‖ψ‖ := by
  classical
  have hsq : ‖projCF ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ⟨s, D, Db⟩ _ ↦ ?_
    rw [projCF_apply]; split_ifs <;> simp
  nlinarith [norm_nonneg (projCF ψ), norm_nonneg ψ]

theorem norm_embedCF_eq {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    ‖embedCF ψ‖ = ‖projCF ψ‖ := by
  classical
  have hsq : ‖embedCF ψ‖ ^ 2 = ‖projCF ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hL : ∑ Dx : ZMod m → Bool, ‖(embedCF ψ).ofLp (s, D, Dx)‖ ^ 2 =
        ∑ Dx ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ IsCFN D Dx),
          ‖ψ.ofLp (s, D, pullDb D Dx)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Dx _ ↦ ?_
      rw [embedCF_apply]; split_ifs <;> simp
    have hR : ∑ Db : Fin L → Bool, ‖(projCF ψ).ofLp (s, D, Db)‖ ^ 2 =
        ∑ Db ∈ Finset.univ.filter (fun Db : Fin L → Bool ↦ IsCF D Db),
          ‖ψ.ofLp (s, D, Db)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Db _ ↦ ?_
      rw [projCF_apply]; split_ifs <;> simp
    rw [hL, hR]
    refine Finset.sum_bij (fun Dx _ ↦ pullDb D Dx) ?_ ?_ ?_ ?_
    · intro Dx hDx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isCF_pullDb (Finset.mem_filter.mp hDx).2⟩
    · intro Dx₁ h₁ Dx₂ h₂ hEq
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      rw [← pushDb_pullDb h1, ← pushDb_pullDb h2, hEq]
    · intro Db hDb
      have h1 := (Finset.mem_filter.mp hDb).2
      exact ⟨pushDb D Db, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCFN_pushDb h1⟩,
        pullDb_pushDb h1⟩
    · intro _ _; rfl
  nlinarith [norm_nonneg (embedCF ψ), norm_nonneg (projCF ψ)]

theorem norm_embedCF_le {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    ‖embedCF ψ‖ ≤ ‖ψ‖ :=
  (norm_embedCF_eq ψ).le.trans (norm_projCF_le ψ)

theorem embedCF_sub {m L : ℕ} {W : Type*}
    (ψ₁ ψ₂ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    embedCF (ψ₁ - ψ₂) = embedCF ψ₁ - embedCF ψ₂ := by
  classical
  ext ⟨s, D, Dx⟩
  simp only [PiLp.sub_apply, embedCF_apply]
  split_ifs <;> simp

theorem embedCF_tensorUnitary {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (V : EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W))
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) :
    embedCF (tensorUnitary V (LinearIsometryEquiv.refl ℂ _) ψ) =
      tensorUnitary V (LinearIsometryEquiv.refl ℂ _) (embedCF ψ) := by
  classical
  have hact : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (φ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) × α))
      (s : ((ZMod m × Bool) × Fin L) × OracleMode × W) (a : α),
      (tensorUnitary V (LinearIsometryEquiv.refl ℂ _) φ).ofLp (s, a) =
        ∑ s' : ((ZMod m × Bool) × Fin L) × OracleMode × W, φ.ofLp (s', a) * (V (ket s')).ofLp s :=
    fun φ s a ↦ by
      conv_lhs => rw [← sum_smul_ket φ]
      simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · rw [← prodState_ket, tensorUnitary_prodState]; simp [prodState_apply, ket_apply]
      · intro a' _ ha'
        rw [← prodState_ket, tensorUnitary_prodState]; simp [prodState_apply, ket_apply, ha'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨s, D, Dx⟩
  rw [embedCF_apply, hact ψ s (D, pullDb D Dx), hact (embedCF ψ) s (D, Dx)]
  by_cases hcf : IsCFN D Dx
  · simp only [hcf, ite_true]
    refine Finset.sum_congr rfl fun s' _ ↦ by rw [embedCF_apply]; simp [hcf]
  · simp only [hcf, ite_false]
    exact (Finset.sum_eq_zero fun s' _ ↦ by rw [embedCF_apply]; simp [hcf]).symm

/-- Support invariant: `ψ` is supported only on collision-free databases with `|suppDb D| ≤ t`. -/
@[expose] def SupportedCF {m L : ℕ} {W : Type*} (t : ℕ)
    (ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))) : Prop :=
  ∀ s D Db, ψ.ofLp (s, D, Db) ≠ 0 → IsCF D Db ∧ (suppDb D).card ≤ t

theorem supportedCF_tensorUnitary {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    (V : EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((ZMod m × Bool) × Fin L) × OracleMode × W))
    {t : ℕ} {ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hψ : SupportedCF t ψ) :
    SupportedCF t (tensorUnitary V (LinearIsometryEquiv.refl ℂ _) ψ) := by
  classical
  intro s D Db hne
  let H := ((ZMod m × Bool) × Fin L) × OracleMode × W
  have hact : (tensorUnitary V (LinearIsometryEquiv.refl ℂ _) ψ).ofLp (s, D, Db) =
      ∑ s' : H, ψ.ofLp (s', D, Db) * (V (ket s')).ofLp s := by
    conv_lhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_eq_single (D, Db)]
    · rw [← prodState_ket, tensorUnitary_prodState]; simp [prodState_apply, ket_apply]
    · intro p _ hp
      rw [← prodState_ket, tensorUnitary_prodState]; simp [prodState_apply, ket_apply, hp.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hact] at hne
  have hex : ∃ s' : H, ψ.ofLp (s', D, Db) * (V (ket s')).ofLp s ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Finset.sum_eq_zero fun s' _ ↦ hall s')
  rcases hex with ⟨s', hs'⟩
  exact hψ s' D Db (left_ne_zero_of_mul hs')

theorem card_suppDb_le_update_succ {m L : ℕ} (D : Fin L → Option (ZMod m))
    (z : Fin L) (a : Option (ZMod m)) :
    (suppDb D).card ≤ (suppDb (Function.update D z a)).card + 1 := by
  have hsub : suppDb D ⊆ insert z (suppDb (Function.update D z a)) := by
    intro i hi
    simp only [suppDb, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hiz : i = z
    · subst hiz; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [Function.update_of_ne hiz] using hi⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem supportedCF_projCF_oracleY {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {ψ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hψ : SupportedCF t ψ) :
    SupportedCF (t + 1) (projCF (oracleY ψ)) := by
  classical
  intro s D Db hne
  rw [projCF_apply] at hne
  by_cases hcf : IsCF D Db
  · simp only [hcf, ite_true] at hne
    refine ⟨hcf, ?_⟩
    rw [oracleY_apply] at hne
    dsimp only at hne
    have hex : ∃ a : Option (ZMod m),
        (siteUY m (Db (effZ s)) (ket none)).ofLp (D (effZ s)) *
          (siteUY m (Db (effZ s)) (ket a)).ofLp none *
          ψ.ofLp (s, Function.update D (effZ s) a, Db) +
        (∑ y : ZMod m, (siteUY m (Db (effZ s)) (ket (some y))).ofLp (D (effZ s)) *
          zmodChar m (effU s) y *
          (siteUY m ((if effV s then Function.update Db (effZ s) (!Db (effZ s)) else Db) (effZ s))
            (ket a)).ofLp (some y)) *
          ψ.ofLp (s, Function.update D (effZ s) a,
            if effV s then Function.update Db (effZ s) (!Db (effZ s)) else Db) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun a _ ↦ hall a)
    rcases hex with ⟨a, ha⟩
    have hcard : (suppDb (Function.update D (effZ s) a)).card ≤ t := by
      by_cases h1 : ψ.ofLp (s, Function.update D (effZ s) a, Db) ≠ 0
      · exact (hψ s (Function.update D (effZ s) a) Db h1).2
      · by_cases h2 : ψ.ofLp (s, Function.update D (effZ s) a,
            if effV s then Function.update Db (effZ s) (!Db (effZ s)) else Db) ≠ 0
        · exact (hψ s (Function.update D (effZ s) a) _ h2).2
        · push Not at h1 h2; rw [h1, h2] at ha; simp at ha
    exact (card_suppDb_le_update_succ D (effZ s) a).trans (Nat.add_le_add_right hcard 1)
  · simp [hcf] at hne

/-! ### 1-Site `stdDecomp` Vector-Level Norm Bounds -/

/-- Phase-diagonal operator on `Option (ZMod m)` fixing `none` and multiplying `some y` by
`zmodChar m u y`. -/
noncomputable def diagPhaseOpt (m : ℕ) (u : ZMod m)
    (v : EuclideanSpace ℂ (Option (ZMod m))) : EuclideanSpace ℂ (Option (ZMod m)) :=
  WithLp.toLp 2 fun o ↦ match o with
    | none => v.ofLp none
    | some y => zmodChar m u y * v.ofLp (some y)

theorem norm_diagPhaseOpt (m : ℕ) [NeZero m] (u : ZMod m)
    (v : EuclideanSpace ℂ (Option (ZMod m))) :
    ‖diagPhaseOpt m u v‖ = ‖v‖ := by
  have hsq : ‖diagPhaseOpt m u v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_option,
      Fintype.sum_option]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change ‖zmodChar m u y * v.ofLp (some y)‖ ^ 2 = _
    rw [norm_mul, zmodChar_norm, one_mul]
  nlinarith [norm_nonneg (diagPhaseOpt m u v), norm_nonneg v]

/-- 1-site compressed phase operator `K_M u v = stdDecomp m (diagPhaseOpt m u (stdDecomp m v))`. -/
noncomputable def kmOp (m : ℕ) [NeZero m] (u : ZMod m)
    (v : EuclideanSpace ℂ (Option (ZMod m))) : EuclideanSpace ℂ (Option (ZMod m)) :=
  stdDecomp m (diagPhaseOpt m u (stdDecomp m v))

theorem kmOp_apply (m : ℕ) [NeZero m] (u : ZMod m)
    (v : EuclideanSpace ℂ (Option (ZMod m))) (c : Option (ZMod m)) :
    (kmOp m u v).ofLp c =
      ∑ a : Option (ZMod m),
        ((stdDecomp m (ket none)).ofLp c * (stdDecomp m (ket a)).ofLp none +
         ∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp c * zmodChar m u y *
           (stdDecomp m (ket a)).ofLp (some y)) * v.ofLp a := by
  have hlin : ∀ w : EuclideanSpace ℂ (Option (ZMod m)),
      (stdDecomp m w).ofLp c = ∑ b : Option (ZMod m), (stdDecomp m (ket b)).ofLp c * w.ofLp b := by
    intro w
    conv_lhs => rw [← sum_smul_ket w]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [kmOp, hlin (diagPhaseOpt m u (stdDecomp m v)), Fintype.sum_option]
  change (stdDecomp m (ket none)).ofLp c * (stdDecomp m v).ofLp none +
    ∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp c *
      (zmodChar m u y * (stdDecomp m v).ofLp (some y)) = _
  have hinner : ∀ b : Option (ZMod m),
      (stdDecomp m v).ofLp b = ∑ a : Option (ZMod m), (stdDecomp m (ket a)).ofLp b * v.ofLp a := by
    intro b
    conv_lhs => rw [← sum_smul_ket v]
    simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [add_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Cauchy–Schwarz helper: `‖(1/√m) ∑_{y : ZMod m} f y‖^2 ≤ ∑_{y : ZMod m} ‖f y‖^2`. -/
theorem norm_sq_avg_sqrt_le (m : ℕ) [NeZero m] (f : ZMod m → ℂ) :
    ‖((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y : ZMod m, f y‖ ^ 2 ≤ ∑ y : ZMod m, ‖f y‖ ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt hm.le]
  have hcs : (∑ y : ZMod m, ‖f y‖) ^ 2 ≤ (m : ℝ) * ∑ y : ZMod m, ‖f y‖ ^ 2 := by
    have hnn : 0 ≤ ∑ a : ZMod m, ∑ b : ZMod m, (‖f a‖ - ‖f b‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ a : ZMod m, ∑ b : ZMod m, (‖f a‖ - ‖f b‖) ^ 2 =
        2 * (m : ℝ) * ∑ y : ZMod m, ‖f y‖ ^ 2 - 2 * (∑ y : ZMod m, ‖f y‖) ^ 2 := by
      have hterm : ∀ a b : ZMod m, (‖f a‖ - ‖f b‖) ^ 2 =
          ‖f a‖ ^ 2 + ‖f b‖ ^ 2 - 2 * (‖f a‖ * ‖f b‖) := fun a b ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have htri : ‖∑ y : ZMod m, f y‖ ^ 2 ≤ (∑ y : ZMod m, ‖f y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  rw [one_div, inv_mul_le_iff₀ hm]
  exact htri.trans hcs

/-- Elementary `‖a + b‖^2 ≤ 2 ‖a‖^2 + 2 ‖b‖^2` in `ℂ`. -/
theorem norm_add_sq_le_two (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Elementary `‖a + b + c‖^2 ≤ 3 (‖a‖^2 + ‖b‖^2 + ‖c‖^2)` in `ℂ`. -/
theorem norm_add3_sq_le_three (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (by linarith [norm_add_le a b])
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- **Off-support `stdDecomp` bound**: if `v (some y₀) = 0`, then
`‖(stdDecomp m v).ofLp (some y₀)‖^2 ≤ (2 / m) * ‖v‖^2`. -/
theorem norm_sq_stdDecomp_some_of_zero (m : ℕ) [NeZero m]
    (v : EuclideanSpace ℂ (Option (ZMod m))) {y₀ : ZMod m} (hz : v.ofLp (some y₀) = 0) :
    ‖(stdDecomp m v).ofLp (some y₀)‖ ^ 2 ≤ (2 / (m : ℝ)) * ‖v‖ ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [stdDecomp_apply_some, hz, zero_add, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow, one_pow, Real.sq_sqrt hm.le]
  have hsub : ‖v.ofLp none -
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y')‖ ^ 2 ≤
      2 * ‖v.ofLp none‖ ^ 2 + 2 * ∑ y' : ZMod m, ‖v.ofLp (some y')‖ ^ 2 := by
    rw [sub_eq_add_neg]
    calc ‖v.ofLp none + -(((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y'))‖ ^ 2
        ≤ 2 * ‖v.ofLp none‖ ^ 2 +
            2 * ‖-(((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y'))‖ ^ 2 :=
          norm_add_sq_le_two _ _
      _ = 2 * ‖v.ofLp none‖ ^ 2 +
            2 * ‖((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y')‖ ^ 2 := by
          rw [norm_neg]
      _ ≤ 2 * ‖v.ofLp none‖ ^ 2 + 2 * ∑ y' : ZMod m, ‖v.ofLp (some y')‖ ^ 2 := by
          linarith [norm_sq_avg_sqrt_le m (fun y' ↦ v.ofLp (some y'))]
  have hvsq : ‖v‖ ^ 2 = ‖v.ofLp none‖ ^ 2 + ∑ y' : ZMod m, ‖v.ofLp (some y')‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  rw [hvsq]
  calc (1 / (m : ℝ)) *
        ‖v.ofLp none - ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, v.ofLp (some y')‖ ^ 2
      ≤ (1 / (m : ℝ)) * (2 * ‖v.ofLp none‖ ^ 2 + 2 * ∑ y' : ZMod m, ‖v.ofLp (some y')‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (2 / (m : ℝ)) * (‖v.ofLp none‖ ^ 2 + ∑ y' : ZMod m, ‖v.ofLp (some y')‖ ^ 2) := by ring

/-- **Lemma K1**: if `v (some y₀) = 0`, then
`‖(kmOp m u v).ofLp (some y₀)‖^2 ≤ (12 / m) * ‖v‖^2`. -/
theorem norm_sq_kmOp_some_of_zero (m : ℕ) [NeZero m] (u : ZMod m)
    (v : EuclideanSpace ℂ (Option (ZMod m))) {y₀ : ZMod m} (hz : v.ofLp (some y₀) = 0) :
    ‖(kmOp m u v).ofLp (some y₀)‖ ^ 2 ≤ (12 / (m : ℝ)) * ‖v‖ ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let φ := stdDecomp m v
  let φ' := diagPhaseOpt m u φ
  have hφ_norm : ‖φ‖ = ‖v‖ := (stdDecomp m).norm_map v
  have hφ'_norm : ‖φ'‖ = ‖v‖ := (norm_diagPhaseOpt m u φ).trans hφ_norm
  have hval : (kmOp m u v).ofLp (some y₀) =
      φ'.ofLp (some y₀) + ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * φ'.ofLp none +
        -(((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
          (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, φ'.ofLp (some y'))) := by
    rw [kmOp, stdDecomp_apply_some]; ring
  rw [hval]
  have h1 : ‖φ'.ofLp (some y₀)‖ ^ 2 ≤ (2 / (m : ℝ)) * ‖v‖ ^ 2 := by
    change ‖zmodChar m u y₀ * (stdDecomp m v).ofLp (some y₀)‖ ^ 2 ≤ _
    rw [norm_mul, zmodChar_norm, one_mul]
    exact norm_sq_stdDecomp_some_of_zero m v hz
  have h2 : ‖((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * φ'.ofLp none‖ ^ 2 ≤ (1 / (m : ℝ)) * ‖v‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt hm.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnone : ‖φ'.ofLp none‖ ^ 2 ≤ ‖φ'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun y _ ↦ sq_nonneg ‖φ'.ofLp (some y)‖]
    rwa [hφ'_norm] at hnone
  have h3 : ‖-(((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
        (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, φ'.ofLp (some y')))‖ ^ 2 ≤
      (1 / (m : ℝ)) * ‖v‖ ^ 2 := by
    rw [norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt hm.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, φ'.ofLp (some y')‖ ^ 2
        ≤ ∑ y' : ZMod m, ‖φ'.ofLp (some y')‖ ^ 2 := norm_sq_avg_sqrt_le m _
      _ ≤ ‖φ'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
          linarith [sq_nonneg ‖φ'.ofLp none‖]
      _ = ‖v‖ ^ 2 := by rw [hφ'_norm]
  calc ‖φ'.ofLp (some y₀) + ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * φ'.ofLp none +
          -(((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
            (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, φ'.ofLp (some y')))‖ ^ 2
      ≤ 3 * (‖φ'.ofLp (some y₀)‖ ^ 2 +
          ‖((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * φ'.ofLp none‖ ^ 2 +
          ‖-(((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
            (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, φ'.ofLp (some y')))‖ ^ 2) :=
        norm_add3_sq_le_three _ _ _
    _ ≤ 3 * ((2 / (m : ℝ)) * ‖v‖ ^ 2 + (1 / (m : ℝ)) * ‖v‖ ^ 2 + (1 / (m : ℝ)) * ‖v‖ ^ 2) := by
        linarith
    _ = (12 / (m : ℝ)) * ‖v‖ ^ 2 := by ring

/-- **Delta vector norm**: `‖stdDecomp m (ket (some y₁)) - ket (some y₁)‖^2 = 2 / m`. -/
theorem norm_sq_stdDecomp_ket_some_sub (m : ℕ) [NeZero m] (y₁ : ZMod m) :
    ‖stdDecomp m (ket (some y₁)) - ket (some y₁)‖ ^ 2 = 2 / (m : ℝ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  have hnone : (stdDecomp m (ket (some y₁)) - ket (some y₁)).ofLp none =
      ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
    rw [PiLp.sub_apply, stdDecomp_apply_none, ket_apply]
    simp only [reduceCtorEq, ite_false, sub_zero]
    rw [Finset.sum_eq_single y₁]
    · simp [ket_apply]
    · intro y _ hy; simp [ket_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsome : ∀ y : ZMod m, (stdDecomp m (ket (some y₁)) - ket (some y₁)).ofLp (some y) =
      -((1 / (m : ℝ) : ℝ) : ℂ) := fun y ↦ by
    rw [PiLp.sub_apply, stdDecomp_apply_some, ket_apply, ket_apply]
    simp only [reduceCtorEq, ite_false, zero_sub, mul_neg]
    rw [Finset.sum_eq_single y₁]
    · simp only [ket_apply, ite_true, mul_one, add_sub_cancel_left]
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hm.le]
    · intro y' _ hy'; simp [ket_apply, hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnone]
  simp_rw [hsome, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt hm.le, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hm.ne']
  ring

/-- **Lemma K2**: `‖kmOp m u (α • ket (some y₁)) - (zmodChar m u y₁ * α) • ket (some y₁)‖^2
≤ (8 / m) * ‖α‖^2`. -/
theorem norm_sq_kmOp_ket_some_sub (m : ℕ) [NeZero m] (u y₁ : ZMod m) (α : ℂ) :
    ‖kmOp m u (α • ket (some y₁)) - (zmodChar m u y₁ * α) • ket (some y₁)‖ ^ 2 ≤
      (8 / (m : ℝ)) * ‖α‖ ^ 2 := by
  let δ : EuclideanSpace ℂ (Option (ZMod m)) := stdDecomp m (ket (some y₁)) - ket (some y₁)
  have hδ : ‖δ‖ ^ 2 = 2 / (m : ℝ) := norm_sq_stdDecomp_ket_some_sub m y₁
  have hdecomp : kmOp m u (α • ket (some y₁)) - (zmodChar m u y₁ * α) • ket (some y₁) =
      α • ((zmodChar m u y₁ • δ) + stdDecomp m (diagPhaseOpt m u δ)) := by
    have h1 : stdDecomp m (α • ket (some y₁)) = α • (ket (some y₁) + δ) := by
      rw [map_smul]; congr 1; simp [δ]
    have h2 : diagPhaseOpt m u (α • (ket (some y₁) + δ)) =
        α • (zmodChar m u y₁ • ket (some y₁) + diagPhaseOpt m u δ) := by
      ext o
      cases o with
      | none => simp [diagPhaseOpt, ket_apply]
      | some y =>
        simp only [diagPhaseOpt, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply,
          Option.some.injEq]
        by_cases hy : y = y₁
        · subst hy; simp; ring
        · simp [hy]; ring
    rw [kmOp, h1, h2, map_smul, map_add, map_smul]
    ext o
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, δ]
    ring
  rw [hdecomp, norm_smul, mul_pow]
  have htri : ‖zmodChar m u y₁ • δ + stdDecomp m (diagPhaseOpt m u δ)‖ ≤ 2 * ‖δ‖ := by
    calc ‖zmodChar m u y₁ • δ + stdDecomp m (diagPhaseOpt m u δ)‖
        ≤ ‖zmodChar m u y₁ • δ‖ + ‖stdDecomp m (diagPhaseOpt m u δ)‖ := norm_add_le _ _
      _ = ‖δ‖ + ‖δ‖ := by
          rw [norm_smul, zmodChar_norm, one_mul, (stdDecomp m).norm_map, norm_diagPhaseOpt]
      _ = 2 * ‖δ‖ := by ring
  have hsq : ‖zmodChar m u y₁ • δ + stdDecomp m (diagPhaseOpt m u δ)‖ ^ 2 ≤ 8 / (m : ℝ) := by
    calc ‖zmodChar m u y₁ • δ + stdDecomp m (diagPhaseOpt m u δ)‖ ^ 2
        ≤ (2 * ‖δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 4 * ‖δ‖ ^ 2 := by ring
      _ = 8 / (m : ℝ) := by rw [hδ]; ring
  calc ‖α‖ ^ 2 * ‖zmodChar m u y₁ • δ + stdDecomp m (diagPhaseOpt m u δ)‖ ^ 2
      ≤ ‖α‖ ^ 2 * (8 / (m : ℝ)) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (8 / (m : ℝ)) * ‖α‖ ^ 2 := mul_comm _ _

/-- Helper: `siteUY m true` is `refl`, so its matrix element is Kronecker delta. -/
theorem siteUY_true_ket_apply (m : ℕ) [NeZero m] (a c : Option (ZMod m)) :
    (siteUY m true (ket a)).ofLp c = if c = a then 1 else 0 := by
  rw [siteUY_true]; simp [ket_apply]

/-- Helper: `siteUY m false` is `stdDecomp m`. -/
theorem siteUY_false_eq (m : ℕ) [NeZero m] : siteUY m false = stdDecomp m :=
  siteUY_false m

/-! ### Single-Step Fiber Bounds: Leakage `E₁` and Coupling Discrepancy `E₂` -/

/-- For fixed `s`, split `D : Fin L → Option (ZMod m)` as `(D₀, c)` where `D₀ z = none`. -/
theorem sum_D_split {m L : ℕ} [NeZero m] (z : Fin L) (f : (Fin L → Option (ZMod m)) → ℝ) :
    ∑ D : Fin L → Option (ZMod m), f D =
      ∑ D₀ ∈ Finset.univ.filter (fun D₀ : Fin L → Option (ZMod m) ↦ D₀ z = none),
        ∑ c : Option (ZMod m), f (Function.update D₀ z c) := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun D _ ↦ ⟨Function.update D z none, D z⟩) ?_ ?_ ?_ ?_
  · intro D _; simp
  · intro D₁ _ D₂ _ h
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg Sigma.snd h
    dsimp only at h1 h2
    funext i
    by_cases hi : i = z
    · subst hi; exact h2
    · have := congrFun h1 i; simpa [Function.update_of_ne hi] using this
  · intro ⟨D₀, c⟩ hmem
    have hDz : D₀ z = none := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).1).2
    refine ⟨Function.update D₀ z c, Finset.mem_univ _, ?_⟩
    refine Sigma.ext ?_ (heq_of_eq (by simp))
    funext i
    by_cases hi : i = z
    · subst hi; simp [hDz]
    · simp [Function.update_of_ne hi]
  · intro D _
    have hEq : Function.update (Function.update D z none) z (D z) = D := by
      funext i; by_cases hi : i = z <;> simp [hi]
    rw [hEq]

/-- Image of `D₀` (with `D₀ z = none`) in `ZMod m`. -/
@[expose] def valSet {m L : ℕ} [NeZero m] [DecidableEq (ZMod m)] (D₀ : Fin L → Option (ZMod m)) :
    Finset (ZMod m) :=
  Finset.univ.filter fun y : ZMod m ↦ ∃ i : Fin L, D₀ i = some y

theorem card_valSet_le_suppDb {m L : ℕ} [NeZero m] [DecidableEq (ZMod m)]
    (D₀ : Fin L → Option (ZMod m)) :
    (valSet D₀).card ≤ (suppDb D₀).card := by
  classical
  let g : Fin L → Finset (ZMod m) := fun i ↦ match D₀ i with | none => ∅ | some y => {y}
  have hsub : valSet D₀ ⊆ (suppDb D₀).biUnion g := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨i, hi⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩, ?_⟩
    simp [g, hi]
  calc (valSet D₀).card
      ≤ ((suppDb D₀).biUnion g).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ suppDb D₀, (g i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ suppDb D₀, 1 := Finset.sum_le_sum fun i _ ↦ by dsimp [g]; cases D₀ i <;> simp
    _ = (suppDb D₀).card := by simp

theorem injD_update_iff {m L : ℕ} [NeZero m] [DecidableEq (ZMod m)]
    {D₀ : Fin L → Option (ZMod m)} {z : Fin L} (hDz : D₀ z = none) (hInj : InjD D₀)
    (c : Option (ZMod m)) :
    InjD (Function.update D₀ z c) ↔ ∀ y : ZMod m, c = some y → y ∉ valSet D₀ := by
  constructor
  · intro h y hy hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨i, hi⟩
    have hiz : i ≠ z := fun heq ↦ by rw [heq, hDz] at hi; simp at hi
    have hEq := h i z y (by simpa [Function.update_of_ne hiz] using hi) (by simp [hy])
    exact hiz hEq
  · intro h i j y hi hj
    by_cases hiz : i = z <;> by_cases hjz : j = z
    · exact hiz.trans hjz.symm
    · subst hiz; simp only [Function.update_self] at hi
      rw [Function.update_of_ne hjz] at hj
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩) (h y hi)
    · subst hjz; simp only [Function.update_self] at hj
      rw [Function.update_of_ne hiz] at hi
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩) (h y hj)
    · rw [Function.update_of_ne hiz] at hi; rw [Function.update_of_ne hjz] at hj
      exact hInj i j y hi hj

/-- **Single-Step Leakage Bound (`E₁`)**: on any state `χ` supported on `IsCF ∧ |suppDb| ≤ t`,
`‖oracleY χ - projCF (oracleY χ)‖^2 ≤ (12 * t / m) * ‖χ‖^2`. -/
theorem norm_sq_oracleY_leak_le {m L : ℕ} [NeZero m] {W : Type*} [Fintype W]
    {t : ℕ} {χ : EuclideanSpace ℂ ((((ZMod m × Bool) × Fin L) × OracleMode × W) ×
      ((Fin L → Option (ZMod m)) × (Fin L → Bool)))}
    (hχ : SupportedCF t χ) :
    ‖oracleY χ - projCF (oracleY χ)‖ ^ 2 ≤ (12 * (t : ℝ) / (m : ℝ)) * ‖χ‖ ^ 2 := by
  classical
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let z := effZ s
  let u := effU s
  let v := effV s
  conv_lhs => rw [Fintype.sum_prod_type, sum_D_split z]
  conv_rhs => rw [Fintype.sum_prod_type, sum_D_split z, Finset.mul_sum]
  refine Finset.sum_le_sum fun D₀ hD₀ ↦ ?_
  have hDz : D₀ z = none := (Finset.mem_filter.mp hD₀).2
  -- If `¬ InjD D₀` or `t < (suppDb D₀).card`, all `χ` entries on `update D₀ z a` vanish!
  by_cases hgood : InjD D₀ ∧ (suppDb D₀).card ≤ t
  · rcases hgood with ⟨hInj, hcard⟩
    let S := valSet D₀
    have hS_le : (S.card : ℝ) ≤ (t : ℝ) :=
      Nat.cast_le.mpr ((card_valSet_le_suppDb D₀).trans hcard)
    -- Split `Db : Fin L → Bool` by `(Db_{-z}, d)` via `update Db₀ z d` with `Db₀ z = false`
    have hsplitDb : ∀ f : (Fin L → Bool) → ℝ,
        ∑ Db : Fin L → Bool, f Db =
          ∑ Db₀ ∈ Finset.univ.filter (fun Db₀ : Fin L → Bool ↦ Db₀ z = false),
            (f Db₀ + f (Function.update Db₀ z true)) := fun f ↦ by
      rw [Finset.sum_add_distrib]
      have hpart : ∑ Db : Fin L → Bool, f Db =
          (∑ Db ∈ Finset.univ.filter (fun Db : Fin L → Bool ↦ Db z = false), f Db) +
          (∑ Db ∈ Finset.univ.filter (fun Db : Fin L → Bool ↦ Db z = true), f Db) := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun Db : Fin L → Bool ↦ Db z = false)]
        congr 1; refine Finset.sum_congr (by ext Db; cases Db z <;> simp) fun _ _ ↦ rfl
      rw [hpart]; congr 1
      refine Finset.sum_bij (fun Db _ ↦ Function.update Db z false) ?_ ?_ ?_ ?_
      · intro Db _; simp
      · intro Db₁ h₁ Db₂ h₂ hEq
        funext i; by_cases hi : i = z
        · subst hi; rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        · have := congrFun hEq i; simpa [Function.update_of_ne hi] using this
      · intro Db₀ hDb₀
        exact ⟨Function.update Db₀ z true, by simp, by
          funext i; by_cases hi : i = z
          · subst hi; simp [(Finset.mem_filter.mp hDb₀).2]
          · simp [Function.update_of_ne hi]⟩
      · intro Db hDb
        have hEq : Function.update (Function.update Db z false) z true = Db := by
          funext i; by_cases hi : i = z
          · subst hi; simp [(Finset.mem_filter.mp hDb).2]
          · simp [Function.update_of_ne hi]
        rw [hEq]
    conv_lhs => rw [Finset.sum_comm, hsplitDb]
    conv_rhs => arg 2; rw [Finset.sum_comm, hsplitDb]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Db₀ hDb₀ ↦ ?_
    have hDbz : Db₀ z = false := (Finset.mem_filter.mp hDb₀).2
    let Db₁ : Fin L → Bool := Function.update Db₀ z true
    have hDb₁z : Db₁ z = true := by simp [Db₁]
    -- If `∃ i ≠ z, D₀ i = none ∧ Db₀ i = true`, then every `(update D₀ z a, Db₀/Db₁)` fails `IsCF`!
    by_cases hbase : ∀ i : Fin L, i ≠ z → D₀ i = none → Db₀ i = false
    · -- Define the 1-site slice vectors `w₀` (at `Db₀`) and `w₁` (at `Db₁`)
      let w₀ : EuclideanSpace ℂ (Option (ZMod m)) :=
        WithLp.toLp 2 fun a ↦ χ.ofLp (s, Function.update D₀ z a, Db₀)
      let w₁ : EuclideanSpace ℂ (Option (ZMod m)) :=
        WithLp.toLp 2 fun a ↦ χ.ofLp (s, Function.update D₀ z a, Db₁)
      have hw₀_zero : ∀ y ∈ S, w₀.ofLp (some y) = 0 := fun y hy ↦ by
        by_contra hne
        have hcf := (hχ s (Function.update D₀ z (some y)) Db₀ hne).1
        exact (injD_update_iff hDz hInj (some y)).mp hcf.2 y rfl hy
      have hw₁_zero : ∀ y ∈ S, w₁.ofLp (some y) = 0 := fun y hy ↦ by
        by_contra hne
        have hcf := (hχ s (Function.update D₀ z (some y)) Db₁ hne).1
        exact (injD_update_iff hDz hInj (some y)).mp hcf.2 y rfl hy
      have hw₁_none : w₁.ofLp none = 0 := by
        by_contra hne
        have hcf := (hχ s (Function.update D₀ z none) Db₁ hne).1
        have := hcf.1 z (by simp); simp [Db₁] at this
      -- Identify the leak indicator: for `(update D₀ z c, Db₀)`, `¬ IsCF ↔ c ∈ some '' S`;
      -- for `(update D₀ z c, Db₁)`, `¬ IsCF ↔ c = none ∨ c ∈ some '' S`.
      have hcf₀ : ∀ c : Option (ZMod m),
          IsCF (Function.update D₀ z c) Db₀ ↔ ∀ y : ZMod m, c = some y → y ∉ S := fun c ↦ by
        rw [IsCF, injD_update_iff hDz hInj c]
        refine and_iff_right fun i hi ↦ ?_
        by_cases hiz : i = z
        · subst hiz; exact hDbz
        · rw [Function.update_of_ne hiz] at hi; exact hbase i hiz hi
      have hcf₁ : ∀ c : Option (ZMod m),
          IsCF (Function.update D₀ z c) Db₁ ↔ c ≠ none ∧ ∀ y : ZMod m, c = some y → y ∉ S :=
        fun c ↦ by
          rw [IsCF, injD_update_iff hDz hInj c]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨fun hc ↦ ?_, h2⟩
            have := h1 z (by simp [hc]); simp [Db₁] at this
          · intro ⟨hne, h2⟩
            refine ⟨fun i hi ↦ ?_, h2⟩
            by_cases hiz : i = z
            · subst hiz; rw [Function.update_self] at hi; exact absurd hi hne
            · rw [Function.update_of_ne hiz] at hi
              simpa [Db₁, Function.update_of_ne hiz] using hbase i hiz hi
      have hleak_norm : ∀ (c : Option (ZMod m)) (Db : Fin L → Bool),
          ‖(oracleY χ - projCF (oracleY χ)).ofLp (s, Function.update D₀ z c, Db)‖ ^ 2 =
            if IsCF (Function.update D₀ z c) Db then 0
            else ‖(oracleY χ).ofLp (s, Function.update D₀ z c, Db)‖ ^ 2 := fun c Db ↦ by
        rw [PiLp.sub_apply, projCF_apply]; split_ifs <;> simp
      have hR_eq : (∑ c : Option (ZMod m), ‖χ.ofLp (s, Function.update D₀ z c, Db₀)‖ ^ 2) +
          (∑ c : Option (ZMod m), ‖χ.ofLp (s, Function.update D₀ z c, Db₁)‖ ^ 2) =
          ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [hR_eq]
      simp_rw [hleak_norm]
      -- Now split on `v = effV s` (`false` vs `true`)!
      cases hv : v
      · -- Case `v = false`: `Db'` equals `Db`!
        have hY₀ : ∀ c : Option (ZMod m),
            (oracleY χ).ofLp (s, Function.update D₀ z c, Db₀) = (kmOp m u w₀).ofLp c := fun c ↦ by
          rw [oracleY_apply, kmOp_apply]
          dsimp only
          simp only [show effZ s = z from rfl, show effU s = u from rfl,
            show effV s = false from hv, Bool.false_eq_true, ite_false, Function.update_self,
            hDbz, siteUY_false_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
            funext i; by_cases hi : i = z <;> simp [hi]
          rw [hupd]; change _ = _ * χ.ofLp (s, Function.update D₀ z a, Db₀)
          rw [add_mul]
        have hY₁ : ∀ c : Option (ZMod m),
            (oracleY χ).ofLp (s, Function.update D₀ z c, Db₁) =
              match c with | none => 0 | some y => zmodChar m u y * w₁.ofLp (some y) := fun c ↦ by
          rw [oracleY_apply]
          dsimp only
          simp only [show effZ s = z from rfl, show effU s = u from rfl,
            show effV s = false from hv, Bool.false_eq_true, ite_false, Function.update_self,
            hDb₁z, siteUY_true_ket_apply]
          have hupd : ∀ a, Function.update (Function.update D₀ z c) z a = Function.update D₀ z a :=
            fun a ↦ by funext i; by_cases hi : i = z <;> simp [hi]
          simp_rw [hupd]
          cases c with
          | none =>
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            cases a with
            | none => simp [show χ.ofLp (s, Function.update D₀ z none, Db₁) = 0 from hw₁_none]
            | some y => simp
          | some y₀ =>
            rw [Finset.sum_eq_single (some y₀)]
            · simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
              rw [Finset.sum_eq_single y₀]
              · simp [w₁]
              · intro y _ hy; simp [hy.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha
              simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
              have hz' : ∑ y : ZMod m, (if some y₀ = some y then (1 : ℂ) else 0) * zmodChar m u y *
                  (if some y = a then (1 : ℂ) else 0) = 0 :=
                Finset.sum_eq_zero fun y _ ↦ by
                  by_cases hy : y₀ = y
                  · subst hy; simp [Ne.symm ha]
                  · simp [hy]
              rw [hz', zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        -- For `Db₁`, leak is identically 0!
        have hleak₁ : ∑ c : Option (ZMod m), (if IsCF (Function.update D₀ z c) Db₁ then (0 : ℝ)
            else ‖(oracleY χ).ofLp (s, Function.update D₀ z c, Db₁)‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rw [hcf₁, hY₁]
          cases c with
          | none => simp
          | some y =>
            by_cases hy : y ∈ S
            · simp [hy, hw₁_zero y hy]
            · simp [hy]
        -- For `Db₀`, leak is sum over `y ∈ S` of `‖kmOp m u w₀ (some y)‖^2 ≤ (12 t / m) ‖w₀‖^2`!
        have hleak₀ : ∑ c : Option (ZMod m), (if IsCF (Function.update D₀ z c) Db₀ then (0 : ℝ)
            else ‖(oracleY χ).ofLp (s, Function.update D₀ z c, Db₀)‖ ^ 2) ≤
            (12 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 := by
          rw [Fintype.sum_option]
          have hnone0 : IsCF (Function.update D₀ z none) Db₀ := (hcf₀ none).mpr (by simp)
          simp only [hnone0, ite_true, zero_add]
          calc ∑ y : ZMod m, (if IsCF (Function.update D₀ z (some y)) Db₀ then (0 : ℝ)
                else ‖(oracleY χ).ofLp (s, Function.update D₀ z (some y), Db₀)‖ ^ 2)
              = ∑ y ∈ S, ‖(kmOp m u w₀).ofLp (some y)‖ ^ 2 := by
                have hflt : Finset.univ.filter (fun y : ZMod m ↦ y ∈ S) = S := by ext y; simp
                rw [← hflt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [hcf₀, hY₀]
                by_cases hy : y ∈ S
                · simp [hy]
                · simp [hy]
            _ ≤ ∑ _y ∈ S, (12 / (m : ℝ)) * ‖w₀‖ ^ 2 :=
                Finset.sum_le_sum fun y hy ↦ norm_sq_kmOp_some_of_zero m u w₀ (hw₀_zero y hy)
            _ = (S.card : ℝ) * ((12 / (m : ℝ)) * ‖w₀‖ ^ 2) := by simp
            _ ≤ (t : ℝ) * ((12 / (m : ℝ)) * ‖w₀‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hS_le (by positivity)
            _ = (12 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 := by ring
        rw [hleak₁, add_zero]
        calc _ ≤ (12 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 := hleak₀
          _ ≤ (12 * (t : ℝ) / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
              nlinarith [sq_nonneg ‖w₁‖, show (0 : ℝ) ≤ 12 * (t : ℝ) / (m : ℝ) by positivity]
      · -- Case `v = true`: `Db₀` flips to `Db₁` and `Db₁` flips to `Db₀`!
        have hY₀ : ∀ y₀ ∈ S, (oracleY χ).ofLp (s, Function.update D₀ z (some y₀), Db₀) =
            ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y : ZMod m, w₀.ofLp (some y)) +
            -((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
              (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                ∑ y : ZMod m, zmodChar m u y * w₁.ofLp (some y)) := fun y₀ hy₀ ↦ by
          rw [oracleY_apply]
          dsimp only
          simp only [show effZ s = z from rfl, show effU s = u from rfl, show effV s = true from hv,
            ite_true, Function.update_self, hDbz, Bool.not_false, siteUY_false_eq,
            show Function.update Db₀ z true = Db₁ from rfl, hDb₁z, siteUY_true_ket_apply]
          have hupd : ∀ a, Function.update (Function.update D₀ z (some y₀)) z a =
              Function.update D₀ z a := fun a ↦ by funext i; by_cases hi : i = z <;> simp [hi]
          simp_rw [hupd, Finset.sum_add_distrib]
          have hpart1 : ∑ a : Option (ZMod m),
                (stdDecomp m (ket none)).ofLp (some y₀) * (stdDecomp m (ket a)).ofLp none *
                  χ.ofLp (s, Function.update D₀ z a, Db₀) =
              ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y : ZMod m, w₀.ofLp (some y)) := by
            rw [Fintype.sum_option]
            have h0 : (stdDecomp m (ket (none : Option (ZMod m)))).ofLp none = 0 := by
              rw [stdDecomp_ket_none, unifOptVec_apply_none]
            have h1 : (stdDecomp m (ket (none : Option (ZMod m)))).ofLp (some y₀) =
                ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
              rw [stdDecomp_ket_none, unifOptVec_apply_some]
            have h2 : ∀ y : ZMod m, (stdDecomp m (ket (some y))).ofLp none =
                ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := fun y ↦ by
              rw [stdDecomp_apply_none, Finset.sum_eq_single y]
              · simp [ket_apply]
              · intro y' _ hy'; simp [ket_apply, hy']
              · intro h; exact absurd (Finset.mem_univ _) h
            simp only [h0, h1, mul_zero, zero_mul, zero_add]
            simp_rw [h2, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by dsimp [w₀]; ring
          have hpart2 : ∑ a : Option (ZMod m),
                (∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp (some y₀) * zmodChar m u y *
                  (if some y = a then (1 : ℂ) else 0)) *
                  χ.ofLp (s, Function.update D₀ z a, Db₁) =
              -((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                  ∑ y : ZMod m, zmodChar m u y * w₁.ofLp (some y)) := by
            rw [Fintype.sum_option]
            have hnone0 : (∑ y : ZMod m, (stdDecomp m (ket (some y))).ofLp (some y₀) *
                zmodChar m u y * (if some y = (none : Option (ZMod m)) then (1 : ℂ) else 0)) = 0 :=
              Finset.sum_eq_zero fun _ _ ↦ by simp
            rw [hnone0, zero_mul, zero_add, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single y]
            · simp only [ite_true, mul_one]
              by_cases hy : y = y₀
              · subst hy; have hz1 := hw₁_zero y hy₀; simp [w₁] at hz1; simp [w₁, hz1]
              · have hM : (stdDecomp m (ket (some y))).ofLp (some y₀) =
                    -((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
                  rw [stdDecomp_apply_some, ket_apply, ket_apply]
                  simp only [Option.some.injEq, Ne.symm hy, reduceCtorEq, ite_false, zero_add,
                    zero_sub, mul_neg]
                  rw [Finset.sum_eq_single y]
                  · simp [ket_apply]
                  · intro y' _ hy'; simp [ket_apply, hy']
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hM]; dsimp [w₁]; ring
            · intro y' _ hy'; simp [hy']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpart1, hpart2]
        have hY₁ : ∀ c : Option (ZMod m),
            (oracleY χ).ofLp (s, Function.update D₀ z c, Db₁) =
              match c with
              | none => 0
              | some y => zmodChar m u y * (stdDecomp m w₀).ofLp (some y) := fun c ↦ by
          rw [oracleY_apply]
          dsimp only
          have hflip : Function.update Db₁ z false = Db₀ := by
            funext i; by_cases hi : i = z
            · subst hi; simp [Db₁, hDbz]
            · simp [Db₁, Function.update_of_ne hi]
          simp only [show effZ s = z from rfl, show effU s = u from rfl, show effV s = true from hv,
            ite_true, Function.update_self, hDb₁z, Bool.not_true, hflip, hDbz,
            siteUY_true_ket_apply, siteUY_false_eq]
          have hupd : ∀ a, Function.update (Function.update D₀ z c) z a = Function.update D₀ z a :=
            fun a ↦ by funext i; by_cases hi : i = z <;> simp [hi]
          simp_rw [hupd]
          cases c with
          | none =>
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            cases a with
            | none => simp [show χ.ofLp (s, Function.update D₀ z none, Db₁) = 0 from hw₁_none]
            | some y => simp
          | some y₀ =>
            dsimp only
            have hlin : (stdDecomp m w₀).ofLp (some y₀) =
                ∑ a : Option (ZMod m), (stdDecomp m (ket a)).ofLp (some y₀) * w₀.ofLp a := by
              conv_lhs => rw [← sum_smul_ket w₀]
              simp only [map_sum, map_smul, ofLp_sum, ofLp_smul]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
            rw [hlin, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
            rw [Finset.sum_eq_single y₀]
            · simp [w₀]; ring
            · intro y _ hy; simp [hy.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hleak₀ : ∑ c : Option (ZMod m), (if IsCF (Function.update D₀ z c) Db₀ then (0 : ℝ)
            else ‖(oracleY χ).ofLp (s, Function.update D₀ z c, Db₀)‖ ^ 2) ≤
            (2 * (t : ℝ) / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
          rw [Fintype.sum_option]
          have hnone0 : IsCF (Function.update D₀ z none) Db₀ := (hcf₀ none).mpr (by simp)
          simp only [hnone0, ite_true, zero_add]
          calc ∑ y : ZMod m, (if IsCF (Function.update D₀ z (some y)) Db₀ then (0 : ℝ)
                else ‖(oracleY χ).ofLp (s, Function.update D₀ z (some y), Db₀)‖ ^ 2)
              = ∑ y ∈ S, ‖(oracleY χ).ofLp (s, Function.update D₀ z (some y), Db₀)‖ ^ 2 := by
                have hflt : Finset.univ.filter (fun y : ZMod m ↦ y ∈ S) = S := by ext y; simp
                rw [← hflt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [hcf₀]
                by_cases hy : y ∈ S
                · simp [hy]
                · simp [hy]
            _ ≤ ∑ _y ∈ S, (2 / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
                refine Finset.sum_le_sum fun y hy ↦ ?_
                rw [hY₀ y hy]
                have hA : ‖((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                    (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, w₀.ofLp (some y'))‖ ^ 2 ≤
                    (1 / (m : ℝ)) * ‖w₀‖ ^ 2 := by
                  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
                    one_pow, Real.sq_sqrt hm.le]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc _ ≤ ∑ y' : ZMod m, ‖w₀.ofLp (some y')‖ ^ 2 := norm_sq_avg_sqrt_le m _
                    _ ≤ ‖w₀‖ ^ 2 := by
                        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
                        linarith [sq_nonneg ‖w₀.ofLp none‖]
                have hB : ‖-((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                    (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                      ∑ y' : ZMod m, zmodChar m u y' * w₁.ofLp (some y'))‖ ^ 2 ≤
                    (1 / (m : ℝ)) * ‖w₁‖ ^ 2 := by
                  rw [neg_mul, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
                    sq_abs, div_pow, one_pow, Real.sq_sqrt hm.le]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc _ ≤ ∑ y' : ZMod m, ‖zmodChar m u y' * w₁.ofLp (some y')‖ ^ 2 :=
                        norm_sq_avg_sqrt_le m _
                    _ = ∑ y' : ZMod m, ‖w₁.ofLp (some y')‖ ^ 2 :=
                        Finset.sum_congr rfl fun y' _ ↦ by rw [norm_mul, zmodChar_norm, one_mul]
                    _ ≤ ‖w₁‖ ^ 2 := by
                        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
                        linarith [sq_nonneg ‖w₁.ofLp none‖]
                have h2 := norm_add_sq_le_two
                  (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                    (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * ∑ y' : ZMod m, w₀.ofLp (some y')))
                  (-((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                    (((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
                      ∑ y' : ZMod m, zmodChar m u y' * w₁.ofLp (some y')))
                have hr : 2 * ((1 / (m : ℝ)) * ‖w₀‖ ^ 2) + 2 * ((1 / (m : ℝ)) * ‖w₁‖ ^ 2) =
                    (2 / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by ring
                linarith
            _ = (S.card : ℝ) * ((2 / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2)) := by simp
            _ ≤ (t : ℝ) * ((2 / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right hS_le (by positivity)
            _ = (2 * (t : ℝ) / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by ring
        have hleak₁ : ∑ c : Option (ZMod m), (if IsCF (Function.update D₀ z c) Db₁ then (0 : ℝ)
            else ‖(oracleY χ).ofLp (s, Function.update D₀ z c, Db₁)‖ ^ 2) ≤
            (2 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 := by
          rw [Fintype.sum_option]
          have hnone0 : (oracleY χ).ofLp (s, Function.update D₀ z none, Db₁) = 0 := hY₁ none
          simp only [hnone0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            ite_self, zero_add]
          calc ∑ y : ZMod m, (if IsCF (Function.update D₀ z (some y)) Db₁ then (0 : ℝ)
                else ‖(oracleY χ).ofLp (s, Function.update D₀ z (some y), Db₁)‖ ^ 2)
              = ∑ y ∈ S, ‖(stdDecomp m w₀).ofLp (some y)‖ ^ 2 := by
                have hflt : Finset.univ.filter (fun y : ZMod m ↦ y ∈ S) = S := by ext y; simp
                rw [← hflt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [hcf₁, hY₁]
                by_cases hy : y ∈ S
                · simp [hy, zmodChar_norm]
                · simp [hy]
            _ ≤ ∑ _y ∈ S, (2 / (m : ℝ)) * ‖w₀‖ ^ 2 :=
                Finset.sum_le_sum fun y hy ↦ norm_sq_stdDecomp_some_of_zero m w₀ (hw₀_zero y hy)
            _ = (S.card : ℝ) * ((2 / (m : ℝ)) * ‖w₀‖ ^ 2) := by simp
            _ ≤ (t : ℝ) * ((2 / (m : ℝ)) * ‖w₀‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hS_le (by positivity)
            _ = (2 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 := by ring
        have hdiff : (12 * (t : ℝ) / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) -
            ((2 * (t : ℝ) / (m : ℝ)) * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) +
              (2 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2) =
            (8 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 + (10 * (t : ℝ) / (m : ℝ)) * ‖w₁‖ ^ 2 := by ring
        have hnn : 0 ≤
            (8 * (t : ℝ) / (m : ℝ)) * ‖w₀‖ ^ 2 + (10 * (t : ℝ) / (m : ℝ)) * ‖w₁‖ ^ 2 := by
          positivity
        linarith
    · -- Base `(D₀, Db₀)` already violates `D₀ i = none → Db₀ i = false` at some `i ≠ z`:
      -- every `χ` entry with `Db₀` or `Db₁` vanishes, so `oracleY χ` vanishes!
      push Not at hbase; rcases hbase with ⟨i₀, hi₀z, hi₀none, hi₀ne⟩
      have hi₀true : Db₀ i₀ = true := Bool.eq_true_of_not_eq_false hi₀ne
      have hχ0 : ∀ (a : Option (ZMod m)) (Db : Fin L → Bool), Db i₀ = true →
          χ.ofLp (s, Function.update D₀ z a, Db) = 0 := fun a Db hbi ↦ by
        by_contra hne
        have hcf := (hχ s (Function.update D₀ z a) Db hne).1
        have := hcf.1 i₀ (by simp [Function.update_of_ne hi₀z, hi₀none])
        rw [hbi] at this; simp at this
      have hY0 : ∀ (c : Option (ZMod m)) (Db : Fin L → Bool), Db i₀ = true →
          (oracleY χ).ofLp (s, Function.update D₀ z c, Db) = 0 := fun c Db hbi ↦ by
        rw [oracleY_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
          funext i; by_cases hi : i = z <;> simp [hi]
        have hbi' : (if effV s then Function.update Db z (!Db z) else Db) i₀ = true := by
          split_ifs <;> simp [Function.update_of_ne hi₀z, hbi]
        rw [hupd, hχ0 a Db hbi, hχ0 a _ hbi']; simp
      have hLHS0 : (∑ c : Option (ZMod m),
            ‖(oracleY χ - projCF (oracleY χ)).ofLp (s, Function.update D₀ z c, Db₀)‖ ^ 2) +
          (∑ c : Option (ZMod m),
            ‖(oracleY χ - projCF (oracleY χ)).ofLp (s, Function.update D₀ z c, Db₁)‖ ^ 2) = 0 := by
        have h1 : ∀ c, (oracleY χ - projCF (oracleY χ)).ofLp (s, Function.update D₀ z c, Db₀) = 0 :=
          fun c ↦ by rw [PiLp.sub_apply, projCF_apply, hY0 c Db₀ hi₀true]; split_ifs <;> simp
        have h2 : ∀ c, (oracleY χ - projCF (oracleY χ)).ofLp (s, Function.update D₀ z c, Db₁) = 0 :=
          fun c ↦ by
            rw [PiLp.sub_apply, projCF_apply,
              hY0 c Db₁ (by simp [Db₁, Function.update_of_ne hi₀z, hi₀true])]
            split_ifs <;> simp
        simp [h1, h2]
      rw [hLHS0]
      exact mul_nonneg (by positivity)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · -- `¬ (InjD D₀ ∧ (suppDb D₀).card ≤ t)`: all `χ` entries on `Function.update D₀ z a` vanish!
    have hχ0 : ∀ (a : Option (ZMod m)) (Db : Fin L → Bool),
        χ.ofLp (s, Function.update D₀ z a, Db) = 0 := fun a Db ↦ by
      by_contra hne
      have ⟨hcf, hcard⟩ := hχ s (Function.update D₀ z a) Db hne
      apply hgood
      refine ⟨fun i j y hi hj ↦ ?_, ?_⟩
      · have hiz : i ≠ z := fun heq ↦ by rw [heq, hDz] at hi; simp at hi
        have hjz : j ≠ z := fun heq ↦ by rw [heq, hDz] at hj; simp at hj
        exact hcf.2 i j y (by simpa [Function.update_of_ne hiz] using hi)
          (by simpa [Function.update_of_ne hjz] using hj)
      · have hsub : suppDb D₀ ⊆ suppDb (Function.update D₀ z a) := by
          intro i hi
          simp only [suppDb, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hiz : i ≠ z := fun heq ↦ by rw [heq, hDz] at hi; simp at hi
          simpa [Function.update_of_ne hiz] using hi
        exact (Finset.card_le_card hsub).trans hcard
    have hY0 : ∀ (c : Option (ZMod m)) (Db : Fin L → Bool),
        (oracleY χ).ofLp (s, Function.update D₀ z c, Db) = 0 := fun c Db ↦ by
      rw [oracleY_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hupd : Function.update (Function.update D₀ z c) z a = Function.update D₀ z a := by
        funext i; by_cases hi : i = z <;> simp [hi]
      rw [hupd, hχ0 a Db, hχ0 a _]; simp
    have hLHS0 : ∑ c : Option (ZMod m), ∑ Db : Fin L → Bool,
        ‖(oracleY χ - projCF (oracleY χ)).ofLp (s, Function.update D₀ z c, Db)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun Db _ ↦ by
        rw [PiLp.sub_apply, projCF_apply, hY0 c Db]; simp
    rw [hLHS0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem diagPhaseOpt_zero (m : ℕ) (u : ZMod m) :
    diagPhaseOpt m u 0 = 0 := by
  ext o; cases o <;> simp [diagPhaseOpt]

theorem kmOp_zero (m : ℕ) [NeZero m] (u : ZMod m) :
    kmOp m u 0 = 0 := by
  rw [kmOp, map_zero, diagPhaseOpt_zero, map_zero]

/-! ### Reusable Fiber Helpers for `Dx : ZMod m → Bool` -/

/-- Set of elements outside `S` where `Dx` is `true`. -/
@[expose] def outSet {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (Dx : ZMod m → Bool) :
    Finset (ZMod m) :=
  Finset.univ.filter fun y : ZMod m ↦ y ∉ S ∧ Dx y = true

theorem mem_outSet_iff {m : ℕ} [NeZero m] {S : Finset (ZMod m)} {Dx : ZMod m → Bool}
    {y : ZMod m} : y ∈ outSet S Dx ↔ y ∉ S ∧ Dx y = true := by
  simp [outSet]

theorem outSet_upd_S {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (Dx : ZMod m → Bool) {y : ZMod m} (hyS : y ∈ S) :
    outSet S (Function.update Dx y (!Dx y)) = outSet S Dx := by
  ext y'
  simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hy' : y' = y
  · subst hy'; simp [hyS]
  · simp [Function.update_of_ne hy']

theorem outSet_upd_C0 {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    {Dx : ZMod m → Bool} (h0 : outSet S Dx = ∅) {y : ZMod m} (hyS : y ∉ S) :
    outSet S (Function.update Dx y (!Dx y)) = {y} := by
  have hxy : Dx y = false := by
    by_contra htrue
    have : y ∈ outSet S Dx := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hyS, Bool.eq_true_of_not_eq_false htrue⟩
    rw [h0] at this; simp at this
  ext y'
  simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hy' : y' = y
  · subst hy'; simp [hyS, hxy]
  · rw [Function.update_of_ne hy']
    refine ⟨fun h' ↦ ?_, fun h' ↦ absurd h' hy'⟩
    have : y' ∈ outSet S Dx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
    rw [h0] at this; simp at this

/-- Flipping `Dx` at `y ∈ S` is an involution on `{Dx | (outSet S Dx).card = k}`. -/
theorem sum_flip_S_eq {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (k : ℕ)
    {y : ZMod m} (hyS : y ∈ S) (F : (ZMod m → Bool) → ℝ) :
    ∑ Dx ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = k),
        F (Function.update Dx y (!Dx y)) =
      ∑ Dx ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = k), F Dx := by
  refine Finset.sum_bij (fun Dx _ ↦ Function.update Dx y (!Dx y)) ?_ ?_ ?_ ?_
  · intro Dx hDx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [outSet_upd_S S Dx hyS]; exact (Finset.mem_filter.mp hDx).2⟩
  · intro D₁ _ D₂ _ hEq
    funext y'; by_cases hy' : y' = y
    · subst hy'; have h := congrFun hEq y'; simpa using h
    · have h := congrFun hEq y'; simpa [Function.update_of_ne hy'] using h
  · intro Dx hDx
    refine ⟨Function.update Dx y (!Dx y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [outSet_upd_S S Dx hyS]; exact (Finset.mem_filter.mp hDx).2⟩, ?_⟩
    funext y'; by_cases hy' : y' = y
    · subst hy'; simp
    · simp [Function.update_of_ne hy']
  · intro _ _; rfl

/-- Bijection `(Dx, y) ↦ Function.update Dx y (!Dx y)` between `C0 × (univ \ S)` and `C1`. -/
theorem sum_C0_sdiff_eq_C1 {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (F : (ZMod m → Bool) → ZMod m → ℝ) :
    ∑ Dx ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 0),
      ∑ y ∈ Finset.univ \ S, F (Function.update Dx y (!Dx y)) y =
    ∑ Dx' ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 1),
      if h : (outSet S Dx').card = 1 then
        F Dx' (Classical.choose (Finset.card_eq_one.mp h))
      else 0 := by
  rw [Finset.sum_sigma' (Finset.univ.filter fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 0)
    (fun _ ↦ Finset.univ \ S)]
  refine Finset.sum_bij (fun p _ ↦ Function.update p.1 p.2 (!p.1 p.2)) ?_ ?_ ?_ ?_
  · intro ⟨Dx, y⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hDx, hy⟩
    have h0 : outSet S Dx = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hDx).2
    have hout := outSet_upd_C0 S h0 (Finset.mem_sdiff.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hout, Finset.card_singleton]⟩
  · intro ⟨Dx₁, y₁⟩ hp₁ ⟨Dx₂, y₂⟩ hp₂ hEq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hDx₁, hy₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hDx₂, hy₂⟩
    have h0₁ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hDx₁).2
    have h0₂ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hDx₂).2
    have h1 := outSet_upd_C0 S h0₁ (Finset.mem_sdiff.mp hy₁).2
    have h2 := outSet_upd_C0 S h0₂ (Finset.mem_sdiff.mp hy₂).2
    rw [hEq] at h1
    have hyEq : y₁ = y₂ := Finset.singleton_injective (h1.symm.trans h2)
    subst hyEq
    have hDxEq : Dx₁ = Dx₂ := by
      funext y'
      by_cases hy' : y' = y₁
      · subst hy'
        have hf1 : Dx₁ y' = false := by
          by_contra ht
          have : y' ∈ outSet S Dx₁ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy₁).2, Bool.eq_true_of_not_eq_false ht⟩
          rw [h0₁] at this; simp at this
        have hf2 : Dx₂ y' = false := by
          by_contra ht
          have : y' ∈ outSet S Dx₂ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy₂).2, Bool.eq_true_of_not_eq_false ht⟩
          rw [h0₂] at this; simp at this
        rw [hf1, hf2]
      · have := congrFun hEq y'; simpa [Function.update_of_ne hy'] using this
    subst hDxEq; rfl
  · intro Dx' hDx'
    rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hDx').2 with ⟨y₁, hy₁_eq⟩
    have hy₁_mem : y₁ ∈ outSet S Dx' := by rw [hy₁_eq]; exact Finset.mem_singleton_self y₁
    have hy₁S : y₁ ∉ S := (Finset.mem_filter.mp hy₁_mem).2.1
    have hxy₁ : Dx' y₁ = true := (Finset.mem_filter.mp hy₁_mem).2.2
    let Dx₀ := Function.update Dx' y₁ false
    have hDx₀ : Dx₀ ∈ Finset.univ.filter (fun Dx : ZMod m → Bool ↦ (outSet S Dx).card = 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_zero.mpr ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y' hy'
      by_cases hy'1 : y' = y₁
      · subst hy'1; simp [outSet, Dx₀] at hy'
      · have : y' ∈ outSet S Dx' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hy').2.1, by
            have h2 := (Finset.mem_filter.mp hy').2.2
            simpa [Dx₀, Function.update_of_ne hy'1] using h2⟩
        rw [hy₁_eq, Finset.mem_singleton] at this; exact hy'1 this
    refine ⟨⟨Dx₀, y₁⟩, Finset.mem_sigma.mpr ⟨hDx₀, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, hy₁S⟩⟩, ?_⟩
    funext y'; by_cases hy' : y' = y₁
    · subst hy'; simp [Dx₀, hxy₁]
    · simp [Dx₀, Function.update_of_ne hy']
  · intro ⟨Dx, y⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hDx, hy⟩
    have h0 := Finset.card_eq_zero.mp (Finset.mem_filter.mp hDx).2
    have hout := outSet_upd_C0 S h0 (Finset.mem_sdiff.mp hy).2
    have hcard1 : (outSet S (Function.update Dx y (!Dx y))).card = 1 := by
      rw [hout, Finset.card_singleton]
    simp only [hcard1, dite_true]
    have hch : Classical.choose (Finset.card_eq_one.mp hcard1) = y :=
      Finset.singleton_injective
        ((Classical.choose_spec (Finset.card_eq_one.mp hcard1)).symm.trans hout)
    rw [hch]

end Papers.arxiv_2608_00741
