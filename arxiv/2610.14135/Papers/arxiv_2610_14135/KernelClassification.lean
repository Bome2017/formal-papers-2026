module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.CoordinateExchange

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Classification of the Pointwise Edge Stabilizer

Formalization under standard Lean axioms of Theorem `\label{thm:edge-state-kernel}` and
Equation `\eqref{eq:prime-exchange-action}` from Section 8 of Yuanming Luo and Hao Hu,
*Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Kernel classification**:
  `primeCoordExchangeHom_mem_edgeStateKernel`, `primeCoordExchange_mem_edgeStateKernel`,
  `primeCoordExchangeHom_eq_one_iff`, `primeCoordExchange_eq_iff`,
  `exists_primeCoordExchange_of_mem_edgeStateKernel`, `primeCoordExchangeHom_range`,
  `edgeStateKernel_eq_bot_iff_isCartesianPrime`, `edgeStateKernelMulEquiv`,
  `finrank_edgeStateKernelQuotient`, `natCard_edgeStateKernel`.
- **Coordinate permutation action (`\eqref{eq:prime-exchange-action}`)**:
  `primePermHom`, `primePermHom_apply`, `primeCoordExchangeHom_mul_conj`,
  `primeCoordExchange_mul_conj`, `edgeStateKernelActionHom`,
  `edgeStateKernelActionHom_apply_mk_ofAdd`, `edgeStateKernelMulEquiv_conj`.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

universe u

section KernelClassification

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private lemma twoToken_tokenPair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) {x y : V} (hxy : x ≠ y) :
    σ.twoToken (tokenPair hxy) = tokenPair (σ.injective.ne hxy) :=
  tokenGraph_two_apply_tokenPair σ hxy

private lemma twoToken_symm_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) : σ.twoToken.symm = σ.symm.twoToken :=
  (Iso.tokenGraph_symm σ 2).symm

private lemma twoToken_symm_trans {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (σ : G ≃g H) (φ : G ≃g K) :
    Iso.twoToken (σ.symm.trans φ) = σ.twoToken.symm.trans φ.twoToken := by
  change Iso.tokenGraph (σ.symm.trans φ) 2 = (σ.tokenGraph 2).symm.trans (φ.tokenGraph 2)
  rw [Iso.tokenGraph_trans, Iso.tokenGraph_symm]

private lemma twoToken_trans {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (σ : G ≃g H) (τ : H ≃g K) :
    Iso.twoToken (σ.trans τ) = σ.twoToken.trans τ.twoToken :=
  Iso.tokenGraph_trans σ τ 2

/-- Every `primeCoordExchangeHom φ x` belongs to `edgeStateKernel G`. -/
theorem primeCoordExchangeHom_mem_edgeStateKernel {V ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F)
    (x : Multiplicative (ι → ZMod 2)) :
    primeCoordExchangeHom φ x ∈ edgeStateKernel G := by
  rw [mem_edgeStateKernel_iff]
  rintro P ⟨u, v, huv, rfl⟩
  rw [primeCoordExchangeHom_apply, RelIso.trans_apply, RelIso.trans_apply, twoToken_tokenPair]
  have hmem : tokenPair (φ.injective.ne huv.ne) ∈ (piBoxProd F).tokenEdgeSet :=
    (tokenPair_mem_tokenEdgeSet_iff (piBoxProd F) _).mpr (φ.map_adj_iff.mpr huv)
  rw [mem_edgeStateKernel_iff.mp (piBoxProdCoordExchangeHom_mem_edgeStateKernel F x) _ hmem]
  exact φ.twoToken.symm_apply_apply (tokenPair huv.ne)

/-- Every `primeCoordExchange φ J` belongs to `edgeStateKernel G`. -/
theorem primeCoordExchange_mem_edgeStateKernel {V ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (J : Set ι) :
    primeCoordExchange φ J ∈ edgeStateKernel G := by
  rw [primeCoordExchange_def]
  exact primeCoordExchangeHom_mem_edgeStateKernel φ _

/-- Kernel characterization for `primeCoordExchangeHom`: `primeCoordExchangeHom φ x = 1` iff
`x.toAdd` is a constant vector in `Submodule.span (ZMod 2) {fun _ ↦ 1}`. -/
theorem primeCoordExchangeHom_eq_one_iff {V ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) (x : Multiplicative (ι → ZMod 2)) :
    primeCoordExchangeHom φ x = 1 ↔
      x.toAdd ∈ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)} := by
  classical
  have hconj : primeCoordExchangeHom φ x = 1 ↔ piBoxProdCoordExchangeHom F x = 1 := by
    constructor
    · intro hx
      refine RelIso.ext fun Q ↦ ?_
      have hP := congrArg (fun α : G.twoTokenGraph ≃g G.twoTokenGraph ↦ α (φ.twoToken.symm Q)) hx
      rw [primeCoordExchangeHom_apply, RelIso.trans_apply, RelIso.trans_apply,
        φ.twoToken.apply_symm_apply] at hP
      have hQ := congrArg φ.twoToken hP
      rwa [φ.twoToken.apply_symm_apply, RelIso.coe_one, id_eq, φ.twoToken.apply_symm_apply] at hQ
    · intro hx
      rw [primeCoordExchangeHom_apply, hx]
      exact RelIso.ext fun P ↦ by simp
  rw [hconj, Submodule.mem_span_singleton]
  constructor
  · intro hx
    by_contra hnc
    have hdiff : ∃ i j : ι, x.toAdd i ≠ x.toAdd j := by
      rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
      · exact False.elim (hnc ⟨0, funext fun i ↦ (hemp.false i).elim⟩)
      · by_contra hall
        push Not at hall
        refine hnc ⟨x.toAdd i₀, funext fun j ↦ ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, mul_one]
        exact hall i₀ j
    obtain ⟨i, j, hij_val⟩ := hdiff
    obtain ⟨i, j, hi, hj⟩ : ∃ i j : ι, x.toAdd i = 1 ∧ x.toAdd j = 0 := by
      rcases zmod2_eq_zero_or_one (x.toAdd i) with hi0 | hi1 <;>
        rcases zmod2_eq_zero_or_one (x.toAdd j) with hj0 | hj1
      · exact (hij_val (hi0.trans hj0.symm)).elim
      · exact ⟨j, i, hj1, hi0⟩
      · exact ⟨i, j, hi1, hj0⟩
      · exact (hij_val (hi1.trans hj1.symm)).elim
    have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; exact one_ne_zero hj
    obtain ⟨ai, bi, habi⟩ := (hF i).nontrivial
    obtain ⟨aj, bj, habj⟩ := (hF j).nontrivial
    let v₀ : ∀ k, W k := fun k ↦ Classical.choice (hF k).nontrivial.to_nonempty
    let mkPt (u : W i) (v : W j) : ∀ k, W k :=
      fun k ↦ if h : k = i then h ▸ u else if h' : k = j then h' ▸ v else v₀ k
    have hmk_i : ∀ u v, mkPt u v i = u := fun u v ↦ by simp [mkPt]
    have hmk_j : ∀ u v, mkPt u v j = v := fun u v ↦ by simp [mkPt, hij.symm]
    let x₀ := mkPt ai aj
    let y₀ := mkPt bi bj
    have hx₀y₀ : x₀ ≠ y₀ := fun h ↦ habi <| by
      have := congrFun h i
      dsimp only [x₀, y₀] at this
      rwa [hmk_i, hmk_i] at this
    have happ := piBoxProdCoordExchangeHom_apply_tokenPair F x.toAdd hx₀y₀
    have hfix : piBoxProdCoordExchangeHom F (Multiplicative.ofAdd x.toAdd) (tokenPair hx₀y₀) =
        tokenPair hx₀y₀ := by
      change piBoxProdCoordExchangeHom F x (tokenPair hx₀y₀) = tokenPair hx₀y₀
      rw [hx]; rfl
    rw [hfix, tokenPair_eq_iff] at happ
    rcases happ with ⟨hL, _⟩ | ⟨hL, _⟩
    · have hLi := congrFun hL i
      simp only [hi, ↓reduceIte, y₀, x₀, hmk_i] at hLi
      exact habi hLi
    · have hLj := congrFun hL j
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp only [hj, h01, ↓reduceIte, x₀, y₀, hmk_j] at hLj
      exact habj hLj
  · rintro ⟨c, hc⟩
    have hconst : x.toAdd = fun _ ↦ c := funext fun i ↦ by simpa using (congrFun hc i).symm
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · have hx1 : x = 1 := Multiplicative.toAdd.injective hconst
      rw [hx1, map_one]
    · refine RelIso.ext fun P ↦ ?_
      obtain ⟨a, b, hab, rfl⟩ := exists_tokenPair_eq P
      change piBoxProdCoordExchangeHom F (Multiplicative.ofAdd x.toAdd) (tokenPair hab) =
        tokenPair hab
      rw [piBoxProdCoordExchangeHom_apply_tokenPair, tokenPair_eq_iff]
      refine .inr ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> simp [congrFun hconst i]

/-- Two prime coordinate exchanges `primeCoordExchange φ J` and `primeCoordExchange φ K` are
equal iff `K = J` or `K = Jᶜ`. -/
theorem primeCoordExchange_eq_iff {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F)
    (J K : Set ι) :
    primeCoordExchange φ J = primeCoordExchange φ K ↔ K = J ∨ K = Jᶜ := by
  classical
  have hmul_one : primeCoordExchange φ J = primeCoordExchange φ K ↔
      primeCoordExchange φ J * primeCoordExchange φ K = 1 :=
    ⟨fun h ↦ h ▸ primeCoordExchange_sq_eq_one φ J, fun h ↦ by
      calc primeCoordExchange φ J
          = primeCoordExchange φ J * (primeCoordExchange φ K * primeCoordExchange φ K) := by
            rw [primeCoordExchange_sq_eq_one, mul_one]
        _ = (primeCoordExchange φ J * primeCoordExchange φ K) * primeCoordExchange φ K :=
            (mul_assoc _ _ _).symm
        _ = primeCoordExchange φ K := by rw [h, one_mul]⟩
  let vJ : ι → ZMod 2 := Set.indicator J (fun _ ↦ 1)
  let vK : ι → ZMod 2 := Set.indicator K (fun _ ↦ 1)
  have hprod : primeCoordExchange φ J * primeCoordExchange φ K =
      primeCoordExchangeHom φ (Multiplicative.ofAdd (vJ + vK)) := by
    rw [primeCoordExchange_def, primeCoordExchange_def, ← map_mul]
    congr 1
  rw [hmul_one, hprod, primeCoordExchangeHom_eq_one_iff hF φ, Submodule.mem_span_singleton]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · rintro ⟨c, hc⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · refine .inl (Set.ext fun i ↦ ?_)
      have hi := congrFun hc i
      simp only [zero_smul, Pi.zero_apply, toAdd_ofAdd, Pi.add_apply, vJ, vK,
        Set.indicator_apply] at hi
      by_cases hJ : i ∈ J <;> by_cases hK : i ∈ K <;> simp [hJ, hK, h11] at hi ⊢
    · refine .inr (Set.ext fun i ↦ ?_)
      have hi := congrFun hc i
      simp only [one_smul, toAdd_ofAdd, Pi.add_apply, vJ, vK, Set.indicator_apply] at hi
      by_cases hJ : i ∈ J <;> by_cases hK : i ∈ K <;> simp [hJ, hK, h11] at hi ⊢
  · rintro (hKJ | hKJ)
    · refine ⟨0, funext fun i ↦ ?_⟩
      simp only [zero_smul, Pi.zero_apply, toAdd_ofAdd, Pi.add_apply, vJ, vK,
        Set.indicator_apply, hKJ]
      by_cases hJ : i ∈ J <;> simp [hJ, h11]
    · refine ⟨1, funext fun i ↦ ?_⟩
      simp only [one_smul, toAdd_ofAdd, Pi.add_apply, vJ, vK, Set.indicator_apply, hKJ]
      by_cases hJ : i ∈ J <;> simp [hJ]

private lemma nonempty_commonNeighbors_of_dist_two {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {x y : V} (hdist : G.dist x y = 2) :
    ∃ v : V, G.Adj v x ∧ G.Adj v y := by
  obtain ⟨w, _, hlen⟩ := hG.exists_path_of_dist x y
  rw [hdist] at hlen
  cases w with
  | nil => simp at hlen
  | @cons _ v _ hxv w' =>
    cases w' with
    | nil => simp at hlen
    | @cons _ z _ hvz w'' =>
      cases w'' with
      | nil => exact ⟨v, hxv.symm, hvz⟩
      | cons _ _ => simp at hlen

private lemma eq_coordExchange_of_mem_edgeStateKernel {V : Type u} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) {α : G.twoTokenGraph ≃g G.twoTokenGraph}
    (hα : α ∈ edgeStateKernel G) (hne : α ≠ 1) :
    ∃ (A B : Type u) (GA : SimpleGraph A) (GB : SimpleGraph B) (ψ : G ≃g GA □ GB),
      Finite A ∧ Finite B ∧ GA.Connected ∧ Nontrivial A ∧ GB.Connected ∧ Nontrivial B ∧
      α = coordExchange ψ := by
  classical
  have hdist2_ex : ∃ (x₀ y₀ : V) (hxy₀ : x₀ ≠ y₀), G.dist x₀ y₀ = 2 ∧
      α (tokenPair hxy₀) ≠ tokenPair hxy₀ := by
    by_contra hnone
    push Not at hnone
    apply hne
    refine eq_of_eq_on_dist_le_two hG α 1 fun x y hxy _ ↦ ?_
    rw [RelIso.coe_one, id_eq]
    have h0 : G.dist x y ≠ 0 := (hG.pos_dist_of_ne hxy).ne'
    rcases (by omega : G.dist x y = 1 ∨ G.dist x y = 2) with h1 | h2
    · exact edgeStateKernel_apply_tokenPair_of_adj hα (dist_eq_one_iff_adj.mp h1)
    · exact hnone x y hxy h2
  obtain ⟨x₀, y₀, hxy₀, hd₀, hmove₀⟩ := hdist2_ex
  obtain ⟨v₀, hvx₀, hvy₀⟩ := nonempty_commonNeighbors_of_dist_two hG hd₀
  have hnr₀ : ¬ localClassRel G α v₀ ⟨x₀, hvx₀⟩ ⟨y₀, hvy₀⟩ :=
    not_localClassRel_iff.mpr ⟨hxy₀, hmove₀⟩
  have hr_para : ∀ (v : V) (x y : G.neighborSet v), ¬ localClassRel G α v x y →
      ∃ (z : V) (hx : G.Adj x.1 z) (hy : G.Adj y.1 z), z ≠ v ∧
        ¬ localClassRel G α x.1 ⟨v, x.2.symm⟩ ⟨z, hx⟩ ∧
        ¬ localClassRel G α z ⟨x.1, hx.symm⟩ ⟨y.1, hy.symm⟩ ∧
        ¬ localClassRel G α y.1 ⟨z, hy⟩ ⟨v, y.2.symm⟩ ∧
        distVector G v + distVector G z = distVector G x.1 + distVector G y.1 := by
    intro v x y hnr
    obtain ⟨d, ⟨hvd, _, had, hbd, _, _, _, _, _, _, _, _, _, _,
      hd_rel, ha_rel, hb_rel, hdist⟩, _⟩ := exists_unique_square_of_not_localClassRel hG hα hnr
    exact ⟨d, had, hbd, hvd.symm, ha_rel, hd_rel, fun h ↦ hb_rel (localClassRel_symm h), hdist⟩
  obtain ⟨color, A, B, GA, GB, ψ_inv, ⟨hGA_conn, hA_nt, hGB_conn, hB_nt⟩, hcol_iff, hedge_col, _⟩ :=
    exists_iso_boxProd_of_affineParallelogram hG (localClassRel G α)
      (localClassRel_equivalence hα) (localClassRel_at_most_two_classes hα)
      ⟨v₀, ⟨x₀, hvx₀⟩, ⟨y₀, hvy₀⟩, hnr₀⟩ (distVector G) (distVector_injective hG) hr_para
  let ψ : G ≃g GA □ GB := ψ_inv.symm
  have _ : Finite (A × B) := Finite.of_equiv V ψ_inv.toEquiv.symm
  have hfinA : Finite A :=
    let b₀ : B := Classical.choice hB_nt.to_nonempty
    Finite.of_injective (fun a ↦ (a, b₀)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hfinB : Finite B :=
    let a₀ : A := Classical.choice hA_nt.to_nonempty
    Finite.of_injective (fun b ↦ (a₀, b)) fun _ _ h ↦ (Prod.mk.inj h).2
  refine ⟨A, B, GA, GB, ψ, hfinA, hfinB, hGA_conn, hA_nt, hGB_conn, hB_nt, ?_⟩
  refine eq_of_eq_on_dist_le_two hG α (coordExchange ψ) fun x y hxy _ ↦ ?_
  have h0 : G.dist x y ≠ 0 := (hG.pos_dist_of_ne hxy).ne'
  rcases (by omega : G.dist x y = 1 ∨ G.dist x y = 2) with h1 | h2
  · have hadj := dist_eq_one_iff_adj.mp h1
    exact (edgeStateKernel_apply_tokenPair_of_adj hα hadj).trans
      (edgeStateKernel_apply_tokenPair_of_adj (coordExchange_mem_edgeStateKernel ψ) hadj).symm
  · obtain ⟨v, hvx, hvy⟩ := nonempty_commonNeighbors_of_dist_two hG h2
    have hcoord_eval : ∀ (u w : V) (huw : u ≠ w),
        coordExchange ψ (tokenPair huw) =
          tokenPair (show ψ.symm ((ψ u).1, (ψ w).2) ≠ ψ.symm ((ψ w).1, (ψ u).2) from
            fun h ↦ huw (ψ.injective (Prod.ext (Prod.mk.inj (ψ.symm.injective h)).1
              (Prod.mk.inj (ψ.symm.injective h)).2.symm))) := fun u w huw ↦ by
      rw [coordExchange_apply, twoToken_tokenPair, boxProdCoordExchange_apply_tokenPair,
        twoToken_symm_eq, twoToken_tokenPair]
    have hedge_dir : ∀ {u : V} (hvu : G.Adj v u),
        (color ⟨s(v, u), hvu⟩ = false → (ψ u).2 = (ψ v).2 ∧ GA.Adj (ψ v).1 (ψ u).1) ∧
        (color ⟨s(v, u), hvu⟩ = true → (ψ u).1 = (ψ v).1 ∧ GB.Adj (ψ v).2 (ψ u).2) := by
      intro u hvu
      have hadj_prod : (GA □ GB).Adj (ψ v) (ψ u) := ψ.map_adj_iff.mpr hvu
      have hmap : ψ_inv.mapEdgeSet ⟨s(ψ v, ψ u), hadj_prod⟩ = ⟨s(v, u), hvu⟩ :=
        Subtype.ext (by simp [ψ])
      refine ⟨fun hf ↦ ?_, fun ht ↦ ?_⟩
      · obtain ⟨a₁, a₂, b, ha₁₂, hse⟩ := (hedge_col ⟨s(ψ v, ψ u), hadj_prod⟩).1.mp (hmap ▸ hf)
        rcases Sym2.eq_iff.mp hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [h2, h1], by rw [h1, h2]; exact ha₁₂⟩
        · exact ⟨by rw [h2, h1], by rw [h1, h2]; exact ha₁₂.symm⟩
      · obtain ⟨a, b₁, b₂, hb₁₂, hse⟩ := (hedge_col ⟨s(ψ v, ψ u), hadj_prod⟩).2.mp (hmap ▸ ht)
        rcases Sym2.eq_iff.mp hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [h2, h1], by rw [h1, h2]; exact hb₁₂⟩
        · exact ⟨by rw [h2, h1], by rw [h1, h2]; exact hb₁₂.symm⟩
    by_cases hrel : localClassRel G α v ⟨x, hvx⟩ ⟨y, hvy⟩
    · have hfix : α (tokenPair hxy) = tokenPair hxy :=
        (localClassRel_apply G α v ⟨x, hvx⟩ ⟨y, hvy⟩).mp hrel hxy
      rw [hfix, hcoord_eval x y hxy]
      have hce : color ⟨s(v, x), hvx⟩ = color ⟨s(v, y), hvy⟩ :=
        (hcol_iff v ⟨x, hvx⟩ ⟨y, hvy⟩).mp hrel
      rcases Bool.dichotomy (color ⟨s(v, x), hvx⟩) with hcx | hcx
      · have hbx := (hedge_dir hvx).1 hcx |>.1
        have hby := (hedge_dir hvy).1 (hce.symm.trans hcx) |>.1
        rw [tokenPair_eq_iff]
        exact .inl ⟨ψ.injective (by
            rw [ψ.apply_symm_apply]; exact Prod.ext rfl (hbx.trans hby.symm)),
          ψ.injective (by rw [ψ.apply_symm_apply]; exact Prod.ext rfl (hby.trans hbx.symm))⟩
      · have hax := (hedge_dir hvx).2 hcx |>.1
        have hay := (hedge_dir hvy).2 (hce.symm.trans hcx) |>.1
        rw [tokenPair_eq_iff]
        exact .inr ⟨ψ.injective (by
            rw [ψ.apply_symm_apply]; exact Prod.ext (hax.trans hay.symm) rfl),
          ψ.injective (by rw [ψ.apply_symm_apply]; exact Prod.ext (hay.trans hax.symm) rfl)⟩
    · obtain ⟨d, ⟨hvd, _, had, hbd, _, _, _, _, _, _, himg, _⟩, _⟩ :=
        exists_unique_square_of_not_localClassRel hG hα hrel
      rw [show tokenPair hxy = tokenPair (hxy : x ≠ y) from rfl, himg, hcoord_eval x y hxy]
      have hne_col : color ⟨s(v, x), hvx⟩ ≠ color ⟨s(v, y), hvy⟩ :=
        fun h ↦ hrel ((hcol_iff v ⟨x, hvx⟩ ⟨y, hvy⟩).mpr h)
      rcases Bool.dichotomy (color ⟨s(v, x), hvx⟩) with hcx | hcx <;>
        rcases Bool.dichotomy (color ⟨s(v, y), hvy⟩) with hcy | hcy
      · exact (hne_col (hcx.trans hcy.symm)).elim
      · obtain ⟨hbx, hGAx⟩ := (hedge_dir hvx).1 hcx
        obtain ⟨hay, hGBy⟩ := (hedge_dir hvy).2 hcy
        let d' : V := ψ.symm ((ψ x).1, (ψ y).2)
        have hvd' : v ≠ d' := fun h ↦ by
          have := congrArg (fun z ↦ (ψ z).1) h
          simp only [d', ψ.apply_symm_apply] at this
          exact hGAx.ne this
        have hxd' : G.Adj x d' := by
          rw [← ψ.map_adj_iff, boxProd_adj]
          simp only [d', ψ.apply_symm_apply]
          exact .inr ⟨by rw [hbx]; exact hGBy, trivial⟩
        have hyd' : G.Adj y d' := by
          rw [← ψ.map_adj_iff, boxProd_adj]
          simp only [d', ψ.apply_symm_apply]
          exact .inl ⟨by rw [hay]; exact hGAx, trivial⟩
        have hd_eq : d' = d := eq_of_mem_commonNeighbors_of_not_localClassRel hα hrel
          ⟨had, hbd⟩ hvd ⟨hxd', hyd'⟩ hvd'
        have hv_eq : ψ.symm ((ψ y).1, (ψ x).2) = v :=
          ψ.injective (by simp [hay, hbx])
        rw [tokenPair_eq_iff]
        exact .inr ⟨hv_eq.symm, hd_eq.symm⟩
      · obtain ⟨hax, hGBx⟩ := (hedge_dir hvx).2 hcx
        obtain ⟨hby, hGAy⟩ := (hedge_dir hvy).1 hcy
        let d' : V := ψ.symm ((ψ y).1, (ψ x).2)
        have hvd' : v ≠ d' := fun h ↦ by
          have := congrArg (fun z ↦ (ψ z).1) h
          simp only [d', ψ.apply_symm_apply] at this
          exact hGAy.ne this
        have hxd' : G.Adj x d' := by
          rw [← ψ.map_adj_iff, boxProd_adj]
          simp only [d', ψ.apply_symm_apply]
          exact .inl ⟨by rw [hax]; exact hGAy, trivial⟩
        have hyd' : G.Adj y d' := by
          rw [← ψ.map_adj_iff, boxProd_adj]
          simp only [d', ψ.apply_symm_apply]
          exact .inr ⟨by rw [hby]; exact hGBx, trivial⟩
        have hd_eq : d' = d := eq_of_mem_commonNeighbors_of_not_localClassRel hα hrel
          ⟨had, hbd⟩ hvd ⟨hxd', hyd'⟩ hvd'
        have hv_eq : ψ.symm ((ψ x).1, (ψ y).2) = v :=
          ψ.injective (by simp [hax, hby])
        rw [tokenPair_eq_iff]
        exact .inl ⟨hv_eq.symm, hd_eq.symm⟩
      · exact (hne_col (hcx.trans hcy.symm)).elim

private lemma coordExchange_eq_primeCoordExchange {V ι : Type*} {W : ι → Type*}
    {A B : Type*} {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)}
    {GA : SimpleGraph A} {GB : SimpleGraph B} [Finite A] [Finite B] [∀ i, Finite (W i)]
    (hA : GA.Connected) (hAnt : Nontrivial A) (hB : GB.Connected) (hBnt : Nontrivial B)
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (ψ : G ≃g GA □ GB) (φ : G ≃g piBoxProd F) :
    ∃ J : Set ι, primeCoordExchange φ J = coordExchange ψ := by
  classical
  obtain ⟨J, _, _, eA, eB, heA, heB⟩ :=
    SimpleGraph.exists_subset_iso_of_boxProd_iso_piBoxProd
      hA hAnt hB hBnt hFconn hF (ψ.symm.trans φ)
  refine ⟨Jᶜ, RelIso.ext fun P ↦ φ.twoToken.injective ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq P
  rw [primeCoordExchange_def, primeCoordExchangeHom_apply, RelIso.trans_apply, RelIso.trans_apply,
    φ.twoToken.apply_symm_apply, twoToken_tokenPair,
    show (Multiplicative.ofAdd (Set.indicator Jᶜ (fun _ ↦ (1 : ZMod 2))) :
      Multiplicative (ι → ZMod 2)) = Multiplicative.ofAdd (Set.indicator Jᶜ (fun _ ↦ 1)) from rfl,
    piBoxProdCoordExchangeHom_apply_tokenPair]
  rw [coordExchange_apply, twoToken_tokenPair, boxProdCoordExchange_apply_tokenPair,
    twoToken_symm_eq, twoToken_tokenPair, twoToken_tokenPair, tokenPair_eq_iff]
  refine .inl ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · change (if Set.indicator Jᶜ (fun _ ↦ (1 : ZMod 2)) i = 1 then φ y i else φ x i) =
      (ψ.symm.trans φ) ((ψ x).1, (ψ y).2) i
    by_cases hi : i ∈ J
    · have hi' : i ∉ Jᶜ := by simpa using hi
      rw [Set.indicator_of_notMem hi', ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        heA (ψ x).1 (ψ y).2 ⟨i, hi⟩]
      have hx : φ x i = (ψ.symm.trans φ) ((ψ x).1, (ψ x).2) i := by
        change φ x i = φ (ψ.symm (ψ x)) i; simp
      rw [hx, heA (ψ x).1 (ψ x).2 ⟨i, hi⟩]
    · rw [Set.indicator_of_mem (show i ∈ Jᶜ from hi), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        heB (ψ x).1 (ψ y).2 ⟨i, hi⟩]
      have hy : φ y i = (ψ.symm.trans φ) ((ψ y).1, (ψ y).2) i := by
        change φ y i = φ (ψ.symm (ψ y)) i; simp
      rw [hy, heB (ψ y).1 (ψ y).2 ⟨i, hi⟩]
  · change (if Set.indicator Jᶜ (fun _ ↦ (1 : ZMod 2)) i = 1 then φ x i else φ y i) =
      (ψ.symm.trans φ) ((ψ y).1, (ψ x).2) i
    by_cases hi : i ∈ J
    · have hi' : i ∉ Jᶜ := by simpa using hi
      rw [Set.indicator_of_notMem hi', ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        heA (ψ y).1 (ψ x).2 ⟨i, hi⟩]
      have hy : φ y i = (ψ.symm.trans φ) ((ψ y).1, (ψ y).2) i := by
        change φ y i = φ (ψ.symm (ψ y)) i; simp
      rw [hy, heA (ψ y).1 (ψ y).2 ⟨i, hi⟩]
    · rw [Set.indicator_of_mem (show i ∈ Jᶜ from hi), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        heB (ψ y).1 (ψ x).2 ⟨i, hi⟩]
      have hx : φ x i = (ψ.symm.trans φ) ((ψ x).1, (ψ x).2) i := by
        change φ x i = φ (ψ.symm (ψ x)) i; simp
      rw [hx, heB (ψ x).1 (ψ x).2 ⟨i, hi⟩]

/-- Every element of `edgeStateKernel G` is a prime coordinate exchange `primeCoordExchange φ J`. -/
theorem exists_primeCoordExchange_of_mem_edgeStateKernel {V : Type u} {ι : Type*}
    {W : ι → Type*} {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V]
    (hG : G.Connected) [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F)
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G) :
    ∃ J : Set ι, primeCoordExchange φ J = α := by
  classical
  by_cases h1 : α = 1
  · subst h1
    refine ⟨∅, ?_⟩
    rw [primeCoordExchange_def, Set.indicator_empty]
    change primeCoordExchangeHom φ 1 = 1
    exact map_one _
  · obtain ⟨_, _, _, _, ψ, _, _, hGA, hA, hGB, hB, rfl⟩ :=
      eq_coordExchange_of_mem_edgeStateKernel hG hα h1
    exact coordExchange_eq_primeCoordExchange hGA hA hGB hB hFconn hF ψ φ

/-- Surjectivity onto `edgeStateKernel G` in multiplicative homomorphism form. -/
theorem primeCoordExchangeHom_range {V : Type u} {ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected)
    [∀ i, Finite (W i)] (hFconn : ∀ i, (F i).Connected)
    (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F) :
    (primeCoordExchangeHom φ).range = edgeStateKernel G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact primeCoordExchangeHom_mem_edgeStateKernel φ x
  · intro α hα
    obtain ⟨J, hJ⟩ := exists_primeCoordExchange_of_mem_edgeStateKernel hG hFconn hF φ hα
    rw [primeCoordExchange_def] at hJ
    exact ⟨_, hJ⟩

/-- The pointwise edge stabilizer `edgeStateKernel G` is trivial iff `G` is Cartesian-prime. -/
theorem edgeStateKernel_eq_bot_iff_isCartesianPrime {V : Type u} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    edgeStateKernel G = ⊥ ↔ G.IsCartesianPrime := by
  constructor
  · intro hbot
    by_contra hnp
    have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r, hr, W, F, _, _, hF, ⟨φ⟩⟩ := exists_piBoxProd_isCartesianPrime G hG hnt
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1
      exact hnp ((Iso.isCartesianPrime_iff (φ.trans (piBoxProdFinOneIso F))).mpr (hF 0))
    let J : Set (Fin r) := {⟨0, hr⟩}
    have hne : primeCoordExchange φ J ≠ 1 := by
      have h0 : primeCoordExchange φ (∅ : Set (Fin r)) = 1 := by
        rw [primeCoordExchange_def, Set.indicator_empty]
        exact map_one _
      rw [← h0, Ne, eq_comm, primeCoordExchange_eq_iff hF φ ∅ J]
      rintro (hJ | hJc)
      · exact absurd (Set.ext_iff.mp hJ ⟨0, hr⟩) (by simp [J])
      · have h1m : (⟨1, by omega⟩ : Fin r) ∈ (∅ : Set (Fin r))ᶜ := by simp
        have h1J : (⟨1, by omega⟩ : Fin r) ∈ J := hJc ▸ h1m
        simp [J] at h1J
    have hmem : primeCoordExchange φ J ∈ edgeStateKernel G :=
      primeCoordExchange_mem_edgeStateKernel φ J
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hne hmem
  · intro hprime
    rw [Subgroup.eq_bot_iff_forall]
    intro α hα
    by_contra hne
    obtain ⟨_, _, _, _, ψ, _, _, _, hA, _, hB, _⟩ :=
      eq_coordExchange_of_mem_edgeStateKernel hG hα hne
    exact (hprime.subsingleton_or_subsingleton _ _ ψ).elim
      (not_subsingleton _) (not_subsingleton _)

/-- Group isomorphism
`Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ ↦ 1}) ≃* edgeStateKernel G`. -/
noncomputable def edgeStateKernelMulEquiv {V : Type u} {ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected)
    [∀ i, Finite (W i)] (hFconn : ∀ i, (F i).Connected)
    (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F) :
    Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)}) ≃*
      edgeStateKernel G :=
  let S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}
  let f₀ : (ι → ZMod 2) → edgeStateKernel G := fun ε ↦
    ⟨primeCoordExchangeHom φ (Multiplicative.ofAdd ε),
      primeCoordExchangeHom_mem_edgeStateKernel φ _⟩
  have hf₀_wd : ∀ a b : ι → ZMod 2, S.quotientRel a b → f₀ a = f₀ b := fun a b hab ↦ by
    rw [Submodule.quotientRel_def] at hab
    have h1 : primeCoordExchangeHom φ (Multiplicative.ofAdd (a - b)) = 1 :=
      (primeCoordExchangeHom_eq_one_iff hF φ _).mpr hab
    have hmul : primeCoordExchangeHom φ (Multiplicative.ofAdd a) *
        (primeCoordExchangeHom φ (Multiplicative.ofAdd b))⁻¹ = 1 := by
      rw [← map_inv, ← ofAdd_neg, ← map_mul, ← ofAdd_add, ← sub_eq_add_neg]
      exact h1
    exact Subtype.ext (mul_inv_eq_one.mp hmul)
  let psi : Multiplicative ((ι → ZMod 2) ⧸ S) →* edgeStateKernel G :=
    { toFun := fun q ↦ Quotient.liftOn' q.toAdd f₀ hf₀_wd
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun q₁ q₂ ↦ by
        induction q₁ using Multiplicative.rec with | _ r₁ =>
        induction q₂ using Multiplicative.rec with | _ r₂ =>
        induction r₁ using Submodule.Quotient.induction_on S with | _ ε₁ =>
        induction r₂ using Submodule.Quotient.induction_on S with | _ ε₂ =>
        exact Subtype.ext (by
          change primeCoordExchangeHom φ (Multiplicative.ofAdd (ε₁ + ε₂)) = _
          rw [ofAdd_add, map_mul]
          rfl) }
  have hbij : Function.Bijective psi := by
    refine ⟨(injective_iff_map_eq_one psi).mpr ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · intro q hq
      have hind : ∀ q₀ : (ι → ZMod 2) ⧸ S,
          psi (Multiplicative.ofAdd q₀) = 1 → Multiplicative.ofAdd q₀ = 1 := fun q₀ ↦
        Submodule.Quotient.induction_on S q₀ fun ε hε ↦ by
          have hε' : primeCoordExchangeHom φ (Multiplicative.ofAdd ε) = 1 :=
            congrArg Subtype.val hε
          have hmem : ε ∈ S :=
            (primeCoordExchangeHom_eq_one_iff hF φ (Multiplicative.ofAdd ε)).mp hε'
          rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
          exact hmem
      exact hind q.toAdd hq
    · have hmem : α ∈ (primeCoordExchangeHom φ).range :=
        (primeCoordExchangeHom_range hG hFconn hF φ).symm ▸ hα
      obtain ⟨x, rfl⟩ := hmem
      exact ⟨Multiplicative.ofAdd (Submodule.Quotient.mk x.toAdd), rfl⟩
  MulEquiv.ofBijective psi hbij

/-- Evaluation of `edgeStateKernelMulEquiv` on a coset representative. -/
@[simp] theorem edgeStateKernelMulEquiv_mk_ofAdd {V : Type u} {ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected)
    [∀ i, Finite (W i)] (hFconn : ∀ i, (F i).Connected)
    (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F) (ε : ι → ZMod 2) :
    (edgeStateKernelMulEquiv hG hFconn hF φ (Multiplicative.ofAdd (Submodule.Quotient.mk ε)) :
        G.twoTokenGraph ≃g G.twoTokenGraph) =
      primeCoordExchangeHom φ (Multiplicative.ofAdd ε) := by
  rfl

/-- Dimension of the coordinate-exchange quotient `(ι → ZMod 2) ⧸ ⟨1⟩` over `ZMod 2`. -/
theorem finrank_edgeStateKernelQuotient (ι : Type*) [Finite ι] [Nonempty ι] :
    Module.finrank (ZMod 2)
      ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)}) =
      Nat.card ι - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := Fintype.ofFinite ι
  have hne : (fun _ : ι ↦ (1 : ZMod 2)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι))
  rw [Submodule.finrank_quotient, Module.finrank_fintype_fun_eq_card, finrank_span_singleton hne,
    ← Nat.card_eq_fintype_card]

private lemma nonempty_of_three_le_natCard_iso_piBoxProd {V ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} (hcard : 3 ≤ Nat.card V)
    (φ : G ≃g piBoxProd F) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  let _ : Unique (∀ i, W i) :=
    ⟨⟨fun i ↦ (hemp.false i).elim⟩, fun f ↦ funext fun i ↦ (hemp.false i).elim⟩
  have h1 : Nat.card V = 1 := (Nat.card_congr φ.toEquiv).trans Nat.card_unique
  omega

/-- Cardinality of the pointwise edge stabilizer: `|edgeStateKernel G| = 2 ^ (Nat.card ι - 1)`. -/
theorem natCard_edgeStateKernel {V : Type u} {ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected) (hcard : 3 ≤ Nat.card V)
    [Finite ι] [∀ i, Finite (W i)] (hFconn : ∀ i, (F i).Connected)
    (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F) :
    Nat.card (edgeStateKernel G) = 2 ^ (Nat.card ι - 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Nonempty ι := nonempty_of_three_le_natCard_iso_piBoxProd hcard φ
  let Q := (ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)}
  have hcardQ : Nat.card Q = 2 ^ Module.finrank (ZMod 2) Q := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Q), Nat.card_zmod]
  calc Nat.card (edgeStateKernel G)
      = Nat.card (Multiplicative Q) :=
        (Nat.card_congr (edgeStateKernelMulEquiv hG hFconn hF φ).toEquiv).symm
    _ = Nat.card Q := Nat.card_congr Multiplicative.toAdd
    _ = 2 ^ Module.finrank (ZMod 2) Q := hcardQ
    _ = 2 ^ (Nat.card ι - 1) := by rw [finrank_edgeStateKernelQuotient ι]

/-- Prime-coordinate permutation homomorphism `(G ≃g G) →* Equiv.Perm ι` induced along
`φ : G ≃g piBoxProd F` (`\eqref{eq:prime-exchange-action}`). -/
noncomputable def primePermHom {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) :
    (G ≃g G) →* Equiv.Perm ι where
  toFun σ := boxProdCoordPermHom hFconn hF (φ.symm.trans (σ.trans φ))
  map_one' := by
    have h : φ.symm.trans ((1 : G ≃g G).trans φ) = 1 :=
      RelIso.ext fun y ↦ φ.apply_symm_apply y
    rw [h, map_one]
  map_mul' σ₁ σ₂ := by
    have h : φ.symm.trans ((σ₁ * σ₂).trans φ) =
        φ.symm.trans (σ₁.trans φ) * φ.symm.trans (σ₂.trans φ) :=
      RelIso.ext fun y ↦ by
        simp only [RelIso.trans_apply, RelIso.mul_apply]
        change φ (σ₁ (σ₂ (φ.symm y))) = φ (σ₁ (φ.symm (φ (σ₂ (φ.symm y)))))
        rw [φ.symm_apply_apply]
    rw [h, map_mul]

/-- Definitional evaluation of `primePermHom`. -/
theorem primePermHom_apply {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) (σ : G ≃g G) :
    primePermHom hFconn hF φ σ = boxProdCoordPermHom hFconn hF (φ.symm.trans (σ.trans φ)) := by
  dsimp [primePermHom]

/-- Conjugation of `primeCoordExchangeHom` by `σ.twoToken` permutes the prime coordinates via
`(primePermHom hFconn hF φ σ)⁻¹` (`\eqref{eq:prime-exchange-action}`). -/
theorem primeCoordExchangeHom_mul_conj {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) (σ : G ≃g G) (x : Multiplicative (ι → ZMod 2)) :
    σ.twoToken * primeCoordExchangeHom φ x * (σ.twoToken)⁻¹ =
      primeCoordExchangeHom φ
        (Multiplicative.ofAdd (x.toAdd ∘ (primePermHom hFconn hF φ σ).symm)) := by
  let ψ : piBoxProd F ≃g piBoxProd F := φ.symm.trans (σ.trans φ)
  let π : Equiv.Perm ι := primePermHom hFconn hF φ σ
  have hπ : π = coordEquiv hFconn hF hFconn hF ψ := by
    dsimp only [π]; rw [primePermHom_apply, boxProdCoordPermHom_apply]
  refine RelIso.ext fun P ↦ φ.twoToken.injective ?_
  simp only [RelIso.mul_apply, primeCoordExchangeHom_apply, RelIso.trans_apply]
  have hleft1 : φ.twoToken ((σ.twoToken)⁻¹ P) = ψ.twoToken.symm (φ.twoToken P) := by
    apply ψ.twoToken.injective
    rw [ψ.twoToken.apply_symm_apply]
    change Iso.twoToken (φ.symm.trans (σ.trans φ)) (φ.twoToken ((σ.twoToken)⁻¹ P)) = φ.twoToken P
    rw [twoToken_symm_trans, twoToken_trans, RelIso.trans_apply, RelIso.trans_apply,
      φ.twoToken.symm_apply_apply, RelIso.apply_inv_self]
  have hleft2 : ∀ Q, φ.twoToken (σ.twoToken (φ.twoToken.symm Q)) = ψ.twoToken Q := fun Q ↦ by
    change φ.twoToken (σ.twoToken (φ.twoToken.symm Q)) =
      Iso.twoToken (φ.symm.trans (σ.trans φ)) Q
    rw [twoToken_symm_trans, twoToken_trans]
    rfl
  rw [φ.twoToken.apply_symm_apply, hleft1, hleft2]
  set Q := φ.twoToken P
  obtain ⟨a, b, hab, hQ⟩ := exists_tokenPair_eq Q
  rw [hQ, twoToken_symm_eq, twoToken_tokenPair,
    show piBoxProdCoordExchangeHom F x =
      piBoxProdCoordExchangeHom F (Multiplicative.ofAdd x.toAdd) from rfl,
    piBoxProdCoordExchangeHom_apply_tokenPair, twoToken_tokenPair,
    piBoxProdCoordExchangeHom_apply_tokenPair, tokenPair_eq_iff]
  have hψ_eq : ∀ j (u₁ u₂ : ∀ k, W k),
      u₁ (π.symm j) = u₂ (π.symm j) → ψ u₁ j = ψ u₂ j := by
    intro j u₁ u₂ hu
    have hij : coordEquiv hFconn hF hFconn hF ψ (π.symm j) = j := by
      rw [← hπ, Equiv.apply_symm_apply]
    have h1 := piBoxProd_apply_coordEquiv hFconn hF hFconn hF ψ u₁ (π.symm j)
    have h2 := piBoxProd_apply_coordEquiv hFconn hF hFconn hF ψ u₂ (π.symm j)
    rw [← hij, h1, h2, hu]
  refine .inl ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩ <;>
    · rw [Function.comp_apply]
      by_cases hk : x.toAdd ((primePermHom hFconn hF φ σ).symm j) = 1
      · simp only [hk, ↓reduceIte]
        exact (hψ_eq j _ (ψ.symm _) (by dsimp only [π]; simp [hk])).trans
          (congrFun (ψ.apply_symm_apply _) j)
      · simp only [hk, ↓reduceIte]
        exact (hψ_eq j _ (ψ.symm _) (by dsimp only [π]; simp [hk])).trans
          (congrFun (ψ.apply_symm_apply _) j)

/-- Conjugation of `primeCoordExchange φ J` by `σ.twoToken` equals
`primeCoordExchange φ ((primePermHom hFconn hF φ σ) '' J)` (`\eqref{eq:prime-exchange-action}`). -/
theorem primeCoordExchange_mul_conj {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) (σ : G ≃g G) (J : Set ι) :
    σ.twoToken * primeCoordExchange φ J * (σ.twoToken)⁻¹ =
      primeCoordExchange φ ((primePermHom hFconn hF φ σ) '' J) := by
  classical
  rw [primeCoordExchange_def, primeCoordExchangeHom_mul_conj hFconn hF φ σ, primeCoordExchange_def]
  congr 2
  ext j
  simp only [toAdd_ofAdd, Function.comp_apply, Set.indicator_apply]
  have him : (primePermHom hFconn hF φ σ).symm j ∈ J ↔ j ∈ (primePermHom hFconn hF φ σ) '' J :=
    ⟨fun h ↦ ⟨(primePermHom hFconn hF φ σ).symm j, h,
        (primePermHom hFconn hF φ σ).apply_symm_apply j⟩,
      fun ⟨i, hi, hij⟩ ↦ hij ▸ ((primePermHom hFconn hF φ σ).symm_apply_apply i).symm ▸ hi⟩
  by_cases hj : (primePermHom hFconn hF φ σ).symm j ∈ J
  · simp only [hj, him.mp hj, ↓reduceIte]
  · simp only [hj, mt him.mpr hj, ↓reduceIte]

private def permActionAddAut {ι : Type*} (π : Equiv.Perm ι) :
    AddAut ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)}) :=
  let S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}
  let e (p : Equiv.Perm ι) : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun ε ↦ ε ∘ p.symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem (p : Equiv.Perm ι) : S ≤ S.comap (e p) := fun ε hε ↦ by
    rw [Submodule.mem_comap]
    rw [Submodule.mem_span_singleton] at hε ⊢
    obtain ⟨c, hc⟩ := hε
    exact ⟨c, funext fun j ↦ congrFun hc (p.symm j)⟩
  let fwd := S.mapQ S (e π) (hmem π)
  let bwd := S.mapQ S (e π.symm) (hmem π.symm)
  { toFun := fwd
    invFun := bwd
    left_inv := fun q ↦ Submodule.Quotient.induction_on S q fun ε ↦ by
      simp only [fwd, bwd, Submodule.mapQ_apply]
      congr 1; ext i; simp [e]
    right_inv := fun q ↦ Submodule.Quotient.induction_on S q fun ε ↦ by
      simp only [fwd, bwd, Submodule.mapQ_apply]
      congr 1; ext i; simp [e]
    map_add' := fwd.map_add }

/-- Action of `G ≃g G` by prime-coordinate permutation on the multiplicative quotient
`Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ ↦ 1})`
(`\eqref{eq:prime-exchange-action}`). -/
noncomputable def edgeStateKernelActionHom {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) :
    (G ≃g G) →*
      MulAut (Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)}))
    where
  toFun σ := AddEquiv.toMultiplicative (permActionAddAut (primePermHom hFconn hF φ σ))
  map_one' := by
    let S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}
    ext q
    induction q using Submodule.Quotient.induction_on S with
    | _ ε =>
      change Multiplicative.ofAdd (Submodule.Quotient.mk (p := S)
        (ε ∘ (primePermHom hFconn hF φ 1).symm)) =
        Multiplicative.ofAdd (Submodule.Quotient.mk (p := S) ε)
      rw [map_one]
      rfl
  map_mul' σ₁ σ₂ := by
    let S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}
    ext q
    induction q using Submodule.Quotient.induction_on S with
    | _ ε =>
      change Multiplicative.ofAdd (Submodule.Quotient.mk (p := S)
        (ε ∘ (primePermHom hFconn hF φ (σ₁ * σ₂)).symm)) =
        Multiplicative.ofAdd (Submodule.Quotient.mk (p := S)
          ((ε ∘ (primePermHom hFconn hF φ σ₂).symm) ∘ (primePermHom hFconn hF φ σ₁).symm))
      rw [map_mul]
      rfl

/-- Evaluation of `edgeStateKernelActionHom` on a coset representative. -/
@[simp] theorem edgeStateKernelActionHom_apply_mk_ofAdd {V ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite ι] [∀ i, Finite (W i)]
    (hFconn : ∀ i, (F i).Connected) (hF : ∀ i, (F i).IsCartesianPrime)
    (φ : G ≃g piBoxProd F) (σ : G ≃g G) (ε : ι → ZMod 2) :
    edgeStateKernelActionHom hFconn hF φ σ (Multiplicative.ofAdd (Submodule.Quotient.mk ε)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk (ε ∘ (primePermHom hFconn hF φ σ).symm)) := by
  dsimp [edgeStateKernelActionHom, permActionAddAut]
  rfl

/-- Equivariance of `edgeStateKernelMulEquiv` under conjugation by `σ.twoToken` and
`edgeStateKernelActionHom` (`\eqref{eq:prime-exchange-action}`). -/
theorem edgeStateKernelMulEquiv_conj {V : Type u} {ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {F : ∀ i, SimpleGraph (W i)} [Finite V] (hG : G.Connected)
    [Finite ι] [∀ i, Finite (W i)] (hFconn : ∀ i, (F i).Connected)
    (hF : ∀ i, (F i).IsCartesianPrime) (φ : G ≃g piBoxProd F) (σ : G ≃g G)
    (q : Multiplicative ((ι → ZMod 2) ⧸ Submodule.span (ZMod 2) {fun _ : ι ↦ (1 : ZMod 2)})) :
    σ.twoToken * (edgeStateKernelMulEquiv hG hFconn hF φ q : G.twoTokenGraph ≃g G.twoTokenGraph) *
        (σ.twoToken)⁻¹ =
      (edgeStateKernelMulEquiv hG hFconn hF φ (edgeStateKernelActionHom hFconn hF φ σ q) :
        G.twoTokenGraph ≃g G.twoTokenGraph) := by
  let S : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}
  have hind : ∀ q₀ : (ι → ZMod 2) ⧸ S,
      σ.twoToken * (edgeStateKernelMulEquiv hG hFconn hF φ (Multiplicative.ofAdd q₀) :
          G.twoTokenGraph ≃g G.twoTokenGraph) * (σ.twoToken)⁻¹ =
        (edgeStateKernelMulEquiv hG hFconn hF φ
          (edgeStateKernelActionHom hFconn hF φ σ (Multiplicative.ofAdd q₀)) :
          G.twoTokenGraph ≃g G.twoTokenGraph) := fun q₀ ↦
    Submodule.Quotient.induction_on S q₀ fun ε ↦ by
      rw [edgeStateKernelMulEquiv_mk_ofAdd, edgeStateKernelActionHom_apply_mk_ofAdd,
        edgeStateKernelMulEquiv_mk_ofAdd]
      exact primeCoordExchangeHom_mul_conj hFconn hF φ σ (Multiplicative.ofAdd ε)
  exact hind q.toAdd

end KernelClassification

end Papers.arxiv_2610_14135
