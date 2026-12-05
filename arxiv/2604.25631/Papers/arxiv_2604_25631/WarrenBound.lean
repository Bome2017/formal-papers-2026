module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2604_25631.VCPseudoDim
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic
import Papers.arxiv_2604_25631.BezoutMilnor
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Warren's Sign-Pattern Theorem and Pseudo-Dimension of Polynomial Families

This module completes the unconditional proof of Warren's theorem (1968) and the resulting
pseudo-dimension bound for real polynomial regression families used in Theorem `thm:tn_pdim`
(Khavari & Rabusseau 2021, Thm. 2) of Nair & Ferrie (arXiv:2604.25631):

1. Elementary finite-edge equivalence-class counting (`card_eqvClass_le_succ_edges`).
2. Local connectedness of regular level sets and the hypersurface cutting lemma
   $b_0(U \setminus S) \le 1 + b_0(S)$ via the complemented-kernel implicit function theorem.
3. Simultaneous Sard general-position shifting of polynomial families (`exists_generic_shifts`).
4. `warren_sign_patterns_le`: for $p_1, \dots, p_m \in \mathbb{R}[x_1, \dots, x_k]$ of total
   degree at most $d$, the number of realized `> 0` / `≤ 0` sign patterns is at most
   $\sum_{j=0}^k \binom{m}{j} (2d)^k$, and for $m \ge k \ge 1$ at most $(2 e d m / k)^k$.
5. `hasFinitePseudoDim_of_polyFamily` and `pseudoDim_of_polyFamily_le`: any hypothesis class
   parameterized by $k$ real weights via polynomials of degree at most $d$ has finite
   pseudo-dimension satisfying $\mathrm{Pdim}(\mathcal{H}) \le 2 k \ln(12 d)$.
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators Topology ContDiff
open Set Filter Function MeasureTheory

/-! ### Finite-Edge Component Counting and `HasAtMostComponents` -/

/-- A subset $X \subseteq \mathbb{R}^k$ has at most $B$ connected components if no $n > B$ points
of $X$ lie in pairwise distinct connected components of $X$. -/
private def HasAtMostComponents {k : ℕ} (X : Set (Fin k → ℝ)) (B : ℕ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Fin k → ℝ), (∀ a, v a ∈ X) →
    (∀ a b, a ≠ b → connectedComponentIn X (v a) ≠ connectedComponentIn X (v b)) → n ≤ B

private lemma hasAtMostComponents_empty {k : ℕ} :
    HasAtMostComponents (∅ : Set (Fin k → ℝ)) 0 := by
  intro n v hv _
  by_cases hn : n = 0
  · exact hn.le
  · exact (hv ⟨0, Nat.pos_of_ne_zero hn⟩).elim

private lemma exists_finset_components_of_hasAtMost {k : ℕ} {X : Set (Fin k → ℝ)} {B : ℕ}
    (hB : HasAtMostComponents X B) :
    ∃ 𝒞 : Finset (Set (Fin k → ℝ)), 𝒞.card ≤ B ∧
      (∀ C ∈ 𝒞, ∃ x ∈ X, C = connectedComponentIn X x) ∧
      (∀ x ∈ X, connectedComponentIn X x ∈ 𝒞) := by
  classical
  let AllC : Set (Set (Fin k → ℝ)) := {C | ∃ x ∈ X, C = connectedComponentIn X x}
  have hfin : AllC.Finite := by
    by_contra hinf
    obtain ⟨T, hT_sub, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    let e : Fin (B + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    have hrep : ∀ a : Fin (B + 1), ∃ x ∈ X, (e a).1 = connectedComponentIn X x := fun a ↦
      hT_sub (e a).2
    choose v hvX hv_eq using hrep
    have hdist : ∀ a b : Fin (B + 1), a ≠ b →
        connectedComponentIn X (v a) ≠ connectedComponentIn X (v b) := by
      intro a b hab heq
      apply hab
      apply e.injective
      exact Subtype.ext ((hv_eq a).trans (heq.trans (hv_eq b).symm))
    have hle := hB (B + 1) v hvX hdist
    omega
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · let e : Fin hfin.toFinset.card ≃ hfin.toFinset :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    have hrep : ∀ a, ∃ x ∈ X, (e a).1 = connectedComponentIn X x := fun a ↦
      hfin.mem_toFinset.mp (e a).2
    choose v hvX hv_eq using hrep
    exact hB hfin.toFinset.card v hvX fun a b hab heq ↦
      hab (e.injective (Subtype.ext ((hv_eq a).trans (heq.trans (hv_eq b).symm))))
  · intro C hC; exact hfin.mem_toFinset.mp hC
  · intro x hx; exact hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩

/-- Elementary graph-connectivity counting: if `F` is a finite subset of an arbitrary type `α` and
all elements of `F` lie in a single equivalence class of the equivalence relation generated by `t`
edges, then `F.card ≤ t + 1`. -/
private lemma card_eqvClass_le_succ_edges {α : Type*} (F : Finset α) :
    ∀ (t : ℕ) (E : Fin t → α × α),
      (∀ a ∈ F, ∀ b ∈ F,
        Relation.EqvGen (fun x y ↦ ∃ e : Fin t, x = (E e).1 ∧ y = (E e).2) a b) →
      F.card ≤ t + 1 := by
  classical
  have hinv : ∀ (t : ℕ) (E : Fin t → α × α),
      let R : α → α → Prop :=
        Relation.EqvGen (fun x y ↦ ∃ e : Fin t, x = (E e).1 ∧ y = (E e).2)
      F.card ≤ (F.image (Quot.mk R)).card + t := by
    intro t
    induction t with
    | zero =>
      intro E R
      have hR_eq : ∀ x y, R x y → x = y := by
        intro x y hxy
        induction hxy with
        | rel _ _ h => rcases h with ⟨e, _⟩; exact e.elim0
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hinj : InjOn (Quot.mk R) F := by
        intro x _ y _ hq
        have hrel : R x y :=
          (Equivalence.quot_mk_eq_iff (Relation.EqvGen.is_equivalence _) x y).mp hq
        exact hR_eq x y hrel
      rw [Finset.card_image_of_injOn hinj, add_zero]
    | succ t ih =>
      intro E R
      let E' : Fin t → α × α := fun i ↦ E i.castSucc
      let R' : α → α → Prop :=
        Relation.EqvGen (fun x y ↦ ∃ e : Fin t, x = (E' e).1 ∧ y = (E' e).2)
      have hih := ih E'
      let u := (E (Fin.last t)).1
      let w := (E (Fin.last t)).2
      have hR'_le : ∀ x y, R' x y → R x y := fun x y h ↦
        Relation.EqvGen.mono (fun _ _ ⟨e, h1, h2⟩ ↦ ⟨e.castSucc, h1, h2⟩) x y h
      have hstep_R : ∀ x y, R x y → R' x y ∨ ((R' x u ∨ R' x w) ∧ (R' y u ∨ R' y w)) := by
        intro x y hxy
        induction hxy with
        | rel a b h =>
          rcases h with ⟨e, rfl, rfl⟩
          refine Fin.lastCases ?_ (fun i ↦ ?_) e
          · right; exact ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
          · left; exact Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩
        | refl _ => exact Or.inl (Relation.EqvGen.refl _)
        | symm _ _ _ ih1 =>
          rcases ih1 with h | ⟨h1, h2⟩
          · exact Or.inl (Relation.EqvGen.symm _ _ h)
          · exact Or.inr ⟨h2, h1⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with h1 | ⟨h1a, h1b⟩
          · rcases ih2 with h2 | ⟨h2a, h2b⟩
            · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
            · refine Or.inr ⟨?_, h2b⟩
              rcases h2a with hbu | hbw
              · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 hbu)
              · exact Or.inr (Relation.EqvGen.trans _ _ _ h1 hbw)
          · rcases ih2 with h2 | ⟨_, h2b⟩
            · refine Or.inr ⟨h1a, ?_⟩
              rcases h1b with hbu | hbw
              · exact Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hbu)
              · exact Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hbw)
            · exact Or.inr ⟨h1a, h2b⟩
      let S' : Finset (Quot R') := F.image (Quot.mk R')
      let S : Finset (Quot R) := F.image (Quot.mk R)
      let π : Quot R' → Quot R := Quot.lift (Quot.mk R) fun a b h ↦ Quot.sound (hR'_le a b h)
      have hπ_img : S'.image π = S := by
        ext q
        simp only [S', S, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨Quot.mk R' x, ⟨x, hx, rfl⟩, rfl⟩
      have hπ_inj_erase : InjOn π (S'.erase (Quot.mk R' w)) := by
        intro q₁ hq₁ q₂ hq₂ hπeq
        obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hq₁).2
        obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hq₂).2
        have hneq1 : Quot.mk R' x₁ ≠ Quot.mk R' w := (Finset.mem_erase.mp hq₁).1
        have hneq2 : Quot.mk R' x₂ ≠ Quot.mk R' w := (Finset.mem_erase.mp hq₂).1
        have hR12 : R x₁ x₂ :=
          (Equivalence.quot_mk_eq_iff (Relation.EqvGen.is_equivalence _) x₁ x₂).mp hπeq
        rcases hstep_R x₁ x₂ hR12 with h | ⟨h1, h2⟩
        · exact Quot.sound h
        · have hx1u : R' x₁ u := h1.resolve_right fun hw ↦ hneq1 (Quot.sound hw)
          have hx2u : R' x₂ u := h2.resolve_right fun hw ↦ hneq2 (Quot.sound hw)
          exact Quot.sound (Relation.EqvGen.trans _ _ _ hx1u (Relation.EqvGen.symm _ _ hx2u))
      have hcard_S' : S'.card ≤ S.card + 1 := by
        have h1 : (S'.erase (Quot.mk R' w)).card ≤ S.card := by
          rw [← Finset.card_image_of_injOn hπ_inj_erase, ← hπ_img]
          exact Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
        have h2 : S'.card ≤ (S'.erase (Quot.mk R' w)).card + 1 := by
          by_cases hm : Quot.mk R' w ∈ S'
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        omega
      calc F.card ≤ S'.card + t := hih
        _ ≤ (S.card + 1) + t := Nat.add_le_add_right hcard_S' t
        _ = S.card + (t + 1) := by omega
  intro t E hall
  let R : α → α → Prop :=
    Relation.EqvGen (fun x y ↦ ∃ e : Fin t, x = (E e).1 ∧ y = (E e).2)
  have hcc : (F.image (Quot.mk R)).card ≤ 1 := by
    by_cases hne : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hsub : F.image (Quot.mk R) ⊆ {Quot.mk R x₀} := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_singleton]
        exact Quot.sound (hall x hx x₀ hx₀)
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hle : F.card ≤ (F.image (Quot.mk R)).card + t := hinv t E
  omega

/-! ### Submersion Local Connectedness and Hypersurface Cutting Lemma -/

private lemma exists_connected_nbhd_regular_level {k : ℕ} {ι : Type*} [Fintype ι]
    {Φ : (Fin k → ℝ) → (ι → ℝ)} (hΦ : ContDiff ℝ 1 Φ)
    {M : Set (Fin k → ℝ)} (hM : M = {x | Φ x = 0})
    (hreg : ∀ x ∈ M, Surjective (fderiv ℝ Φ x))
    {W : Set (Fin k → ℝ)} (hW : IsOpen W) {x : Fin k → ℝ} (hxM : x ∈ M) (hxW : x ∈ W) :
    ∃ V : Set (Fin k → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsConnected (M ∩ V) := by
  have hstr : HasStrictFDerivAt Φ (fderiv ℝ Φ x) x :=
    hΦ.contDiffAt.hasStrictFDerivAt ((hΦ.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero
  have hrange : (fderiv ℝ Φ x).range = ⊤ :=
    Submodule.eq_top_iff'.mpr fun y ↦ hreg x hxM y
  have hker : (fderiv ℝ Φ x).ker.ClosedComplemented :=
    (fderiv ℝ Φ x).ker_closedComplemented_of_finiteDimensional_range
  let e := hstr.implicitToOpenPartialHomeomorphOfComplemented Φ (fderiv ℝ Φ x) hrange hker
  have hx_src : x ∈ e.source :=
    hstr.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
  have hΦx : Φ x = 0 := by rw [hM] at hxM; exact hxM
  have hex : e x = (0, 0) := by
    rw [hstr.implicitToOpenPartialHomeomorphOfComplemented_self hrange hker, hΦx]
  have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.open_target.inter (e.continuousOn_symm.isOpen_inter_preimage e.open_target hW) |>
      fun h ↦ by simpa [Set.inter_assoc] using h
  have h0_mem : ((0 : ι → ℝ), (0 : (fderiv ℝ Φ x).ker)) ∈ e.target ∩ e.symm ⁻¹' W := by
    refine ⟨?_, ?_⟩
    · rw [← hex]; exact e.map_source hx_src
    · rw [Set.mem_preimage, ← hex, e.left_inv hx_src]; exact hxW
  rw [Metric.isOpen_iff] at hopen_tgt
  obtain ⟨ε, hε_pos, hball⟩ := hopen_tgt (0, 0) h0_mem
  let B : Set ((ι → ℝ) × (fderiv ℝ Φ x).ker) :=
    Metric.ball (0 : ι → ℝ) ε ×ˢ Metric.ball (0 : (fderiv ℝ Φ x).ker) ε
  have hB_sub : B ⊆ e.target ∩ e.symm ⁻¹' W := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩
  let V : Set (Fin k → ℝ) := e.symm '' B
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hV_open : IsOpen V := by
    have hV_eq : V = e.source ∩ e ⁻¹' B := by
      ext y
      constructor
      · rintro ⟨p, hpB, rfl⟩
        have hpt : p ∈ e.target := (hB_sub hpB).1
        exact ⟨e.map_target hpt, by rw [Set.mem_preimage, e.right_inv hpt]; exact hpB⟩
      · rintro ⟨hy_src, hyB⟩
        exact ⟨e y, hyB, e.left_inv hy_src⟩
    rw [hV_eq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source hB_open
  have hMV : M ∩ V = e.symm '' (({0} : Set (ι → ℝ)) ×ˢ Metric.ball (0 : (fderiv ℝ Φ x).ker) ε) := by
    ext y
    constructor
    · rintro ⟨hyM, ⟨p, hpB, rfl⟩⟩
      have hpt : p ∈ e.target := (hB_sub hpB).1
      have h1 : (e (e.symm p)).1 = Φ (e.symm p) := by
        rw [hstr.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker]
      rw [e.right_inv hpt] at h1
      have hp1 : p.1 = 0 := h1.trans (by rw [hM] at hyM; exact hyM)
      exact ⟨p, ⟨hp1, hpB.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      have hpB : p ∈ B :=
        ⟨by rw [Set.mem_singleton_iff.mp hp1]; exact Metric.mem_ball_self hε_pos, hp2⟩
      have hpt : p ∈ e.target := (hB_sub hpB).1
      have h1 : (e (e.symm p)).1 = Φ (e.symm p) := by
        rw [hstr.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker]
      rw [e.right_inv hpt] at h1
      refine ⟨?_, ⟨p, hpB, rfl⟩⟩
      rw [hM]; exact h1.symm.trans hp1
  have hMV_conn : IsConnected (M ∩ V) := by
    rw [hMV]
    have hdom_conn : IsConnected (({0} : Set (ι → ℝ)) ×ˢ Metric.ball (0 : (fderiv ℝ Φ x).ker) ε) :=
      (isConnected_singleton (x := (0 : ι → ℝ))).prod
        ((convex_ball (0 : (fderiv ℝ Φ x).ker) ε).isConnected
          ⟨0, Metric.mem_ball_self hε_pos⟩)
    refine hdom_conn.image e.symm (e.continuousOn_symm.mono ?_)
    intro p hp
    exact (hB_sub ⟨by rw [Set.mem_singleton_iff.mp hp.1]; exact Metric.mem_ball_self hε_pos,
      hp.2⟩).1
  refine ⟨V, hV_open, ⟨(0, 0), ⟨Metric.mem_ball_self hε_pos, Metric.mem_ball_self hε_pos⟩,
    by rw [← hex, e.left_inv hx_src]⟩, ?_, hMV_conn⟩
  rintro _ ⟨p, hpB, rfl⟩
  exact (hB_sub hpB).2

private lemma exists_open_eq_connectedComponentIn_regular_level {k : ℕ} {ι : Type*} [Fintype ι]
    {Φ : (Fin k → ℝ) → (ι → ℝ)} (hΦ : ContDiff ℝ 1 Φ)
    {M : Set (Fin k → ℝ)} (hM : M = {x | Φ x = 0})
    (hreg : ∀ x ∈ M, Surjective (fderiv ℝ Φ x))
    {W : Set (Fin k → ℝ)} (hW : IsOpen W) {x : Fin k → ℝ} (_hx : x ∈ M ∩ W) :
    ∃ O : Set (Fin k → ℝ), IsOpen O ∧ O ⊆ W ∧ connectedComponentIn (M ∩ W) x = M ∩ O := by
  let C := connectedComponentIn (M ∩ W) x
  have hloc : ∀ y : C, ∃ V : Set (Fin k → ℝ), IsOpen V ∧ y.1 ∈ V ∧ V ⊆ W ∧ IsConnected (M ∩ V) := by
    intro y
    have hy : y.1 ∈ M ∩ W := connectedComponentIn_subset (M ∩ W) x y.2
    exact exists_connected_nbhd_regular_level hΦ hM hreg hW hy.1 hy.2
  choose V hV_open hV_mem hV_sub hV_conn using hloc
  refine ⟨⋃ y : C, V y, isOpen_iUnion hV_open, Set.iUnion_subset hV_sub, ?_⟩
  ext z
  constructor
  · intro hz
    have hzM : z ∈ M := (connectedComponentIn_subset (M ∩ W) x hz).1
    exact ⟨hzM, Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hV_mem ⟨z, hz⟩⟩⟩
  · rintro ⟨hzM, hzU⟩
    obtain ⟨y, hyV⟩ := Set.mem_iUnion.mp hzU
    have hsub : M ∩ V y ⊆ M ∩ W := Set.inter_subset_inter_right M (hV_sub y)
    have hcomp_eq : connectedComponentIn (M ∩ W) y.1 = C := (connectedComponentIn_eq y.2).symm
    change z ∈ C
    rw [← hcomp_eq]
    exact (hV_conn y).isPreconnected.subset_connectedComponentIn
      ⟨(connectedComponentIn_subset (M ∩ W) x y.2).1, hV_mem y⟩ hsub ⟨hzM, hyV⟩

private lemma exists_slice_nbhd_hypersurface {k : ℕ} {ι : Type*} [Fintype ι]
    {Φ : (Fin k → ℝ) → (ι → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {M : Set (Fin k → ℝ)} (hM : M = {x | Φ x = 0})
    {W₀ : Set (Fin k → ℝ)} (hW₀ : IsOpen W₀) {x : Fin k → ℝ}
    (hxM : x ∈ M) (hxW₀ : x ∈ W₀) (hfx : f x = 0)
    (hregS : Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ (Φ y, f y)) x)) :
    ∃ (Vx : Set (Fin k → ℝ)) (yp ym : Fin k → ℝ),
      IsOpen Vx ∧ x ∈ Vx ∧ Vx ⊆ W₀ ∧
      yp ∈ (M ∩ Vx) ∩ {y | 0 < f y} ∧
      ym ∈ (M ∩ Vx) ∩ {y | f y < 0} ∧
      IsConnected ((M ∩ Vx) ∩ {y | 0 < f y}) ∧
      IsConnected ((M ∩ Vx) ∩ {y | f y < 0}) ∧
      IsConnected ((M ∩ Vx) ∩ {y | f y = 0}) := by
  let Ψ : (Fin k → ℝ) → (ι → ℝ) × ℝ := fun y ↦ (Φ y, f y)
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.prodMk hf
  have hstr : HasStrictFDerivAt Ψ (fderiv ℝ Ψ x) x :=
    hΨ.contDiffAt.hasStrictFDerivAt ((hΨ.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero
  have hrange : (fderiv ℝ Ψ x).range = ⊤ :=
    Submodule.eq_top_iff'.mpr fun y ↦ hregS y
  have hker : (fderiv ℝ Ψ x).ker.ClosedComplemented :=
    (fderiv ℝ Ψ x).ker_closedComplemented_of_finiteDimensional_range
  let e := hstr.implicitToOpenPartialHomeomorphOfComplemented Ψ (fderiv ℝ Ψ x) hrange hker
  have hx_src : x ∈ e.source :=
    hstr.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
  have hΨx : Ψ x = (0, 0) := Prod.ext (by rw [hM] at hxM; exact hxM) hfx
  have hex : e x = ((0, 0), 0) := by
    rw [hstr.implicitToOpenPartialHomeomorphOfComplemented_self hrange hker, hΨx]
  have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' W₀) :=
    e.open_target.inter (e.continuousOn_symm.isOpen_inter_preimage e.open_target hW₀) |>
      fun h ↦ by simpa [Set.inter_assoc] using h
  have h0_mem : (((0 : ι → ℝ), (0 : ℝ)), (0 : (fderiv ℝ Ψ x).ker)) ∈
      e.target ∩ e.symm ⁻¹' W₀ := by
    refine ⟨?_, ?_⟩
    · rw [← hex]; exact e.map_source hx_src
    · rw [Set.mem_preimage, ← hex, e.left_inv hx_src]; exact hxW₀
  rw [Metric.isOpen_iff] at hopen_tgt
  obtain ⟨ε, hε_pos, hball⟩ := hopen_tgt ((0, 0), 0) h0_mem
  let B : Set (((ι → ℝ) × ℝ) × (fderiv ℝ Ψ x).ker) :=
    (Metric.ball (0 : ι → ℝ) ε ×ˢ Metric.ball (0 : ℝ) ε) ×ˢ
      Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε
  have hB_sub : B ⊆ e.target ∩ e.symm ⁻¹' W₀ := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨⟨Metric.mem_ball.mp hp.1.1, Metric.mem_ball.mp hp.1.2⟩, Metric.mem_ball.mp hp.2⟩
  let Vx : Set (Fin k → ℝ) := e.symm '' B
  have hB_open : IsOpen B :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).prod Metric.isOpen_ball
  have hVx_open : IsOpen Vx := by
    have hVx_eq : Vx = e.source ∩ e ⁻¹' B := by
      ext y
      constructor
      · rintro ⟨p, hpB, rfl⟩
        have hpt : p ∈ e.target := (hB_sub hpB).1
        exact ⟨e.map_target hpt, by rw [Set.mem_preimage, e.right_inv hpt]; exact hpB⟩
      · rintro ⟨hy_src, hyB⟩
        exact ⟨e y, hyB, e.left_inv hy_src⟩
    rw [hVx_eq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source hB_open
  have he_val : ∀ p ∈ B, Φ (e.symm p) = p.1.1 ∧ f (e.symm p) = p.1.2 := by
    intro p hpB
    have hpt : p ∈ e.target := (hB_sub hpB).1
    have h1 : (e (e.symm p)).1 = Ψ (e.symm p) := by
      rw [hstr.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker]
    rw [e.right_inv hpt] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
  have hslice : ∀ (J : Set ℝ), J ⊆ Metric.ball (0 : ℝ) ε →
      (M ∩ Vx) ∩ {y | f y ∈ J} =
        e.symm '' ((({0} : Set (ι → ℝ)) ×ˢ J) ×ˢ Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε) := by
    intro J hJ
    ext y
    constructor
    · rintro ⟨⟨hyM, ⟨p, hpB, rfl⟩⟩, hyJ⟩
      have ⟨hΦp, hfp⟩ := he_val p hpB
      refine ⟨p, ⟨⟨?_, ?_⟩, hpB.2⟩, rfl⟩
      · rw [Set.mem_singleton_iff, ← hΦp]; rw [hM] at hyM; exact hyM
      · rwa [← hfp]
    · rintro ⟨p, ⟨⟨hp1, hpJ⟩, hp2⟩, rfl⟩
      have hpB : p ∈ B :=
        ⟨⟨by rw [Set.mem_singleton_iff.mp hp1]; exact Metric.mem_ball_self hε_pos, hJ hpJ⟩, hp2⟩
      have ⟨hΦp, hfp⟩ := he_val p hpB
      refine ⟨⟨?_, ⟨p, hpB, rfl⟩⟩, ?_⟩
      · rw [hM]; change Φ (e.symm p) = 0; rw [hΦp]; exact hp1
      · change f (e.symm p) ∈ J; rwa [hfp]
  have hIoo_pos_sub : Set.Ioo (0 : ℝ) ε ⊆ Metric.ball (0 : ℝ) ε := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  have hIoo_neg_sub : Set.Ioo (-ε) (0 : ℝ) ⊆ Metric.ball (0 : ℝ) ε := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]
  have hzero_sub : ({0} : Set ℝ) ⊆ Metric.ball (0 : ℝ) ε := fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht]; exact Metric.mem_ball_self hε_pos
  have hP : (M ∩ Vx) ∩ {y | 0 < f y} =
      e.symm '' ((({0} : Set (ι → ℝ)) ×ˢ Set.Ioo (0 : ℝ) ε) ×ˢ
        Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε) := by
    have h1 : (M ∩ Vx) ∩ {y | 0 < f y} = (M ∩ Vx) ∩ {y | f y ∈ Set.Ioo (0 : ℝ) ε} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hyM, ⟨p, hpB, rfl⟩⟩, hpos⟩
        have ⟨_, hfp⟩ := he_val p hpB
        have hlt : f (e.symm p) < ε := by
          have := Metric.mem_ball.mp hpB.1.2
          rw [Real.dist_eq, sub_zero] at this
          rw [hfp]; exact (le_abs_self _).trans_lt this
        exact ⟨⟨hyM, ⟨p, hpB, rfl⟩⟩, hpos, hlt⟩
      · rintro ⟨h1, hpos, _⟩; exact ⟨h1, hpos⟩
    rw [h1, hslice _ hIoo_pos_sub]
  have hN : (M ∩ Vx) ∩ {y | f y < 0} =
      e.symm '' ((({0} : Set (ι → ℝ)) ×ˢ Set.Ioo (-ε) (0 : ℝ)) ×ˢ
        Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε) := by
    have h1 : (M ∩ Vx) ∩ {y | f y < 0} = (M ∩ Vx) ∩ {y | f y ∈ Set.Ioo (-ε) (0 : ℝ)} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hyM, ⟨p, hpB, rfl⟩⟩, hneg⟩
        have ⟨_, hfp⟩ := he_val p hpB
        have hgt : -ε < f (e.symm p) := by
          have := Metric.mem_ball.mp hpB.1.2
          rw [Real.dist_eq, sub_zero, abs_lt] at this
          rw [hfp]; exact this.1
        exact ⟨⟨hyM, ⟨p, hpB, rfl⟩⟩, hgt, hneg⟩
      · rintro ⟨h1, _, hneg⟩; exact ⟨h1, hneg⟩
    rw [h1, hslice _ hIoo_neg_sub]
  have hZ : (M ∩ Vx) ∩ {y | f y = 0} =
      e.symm '' ((({0} : Set (ι → ℝ)) ×ˢ ({0} : Set ℝ)) ×ˢ
        Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε) := hslice _ hzero_sub
  have hconn_img : ∀ (J : Set ℝ), J ⊆ Metric.ball (0 : ℝ) ε → IsConnected J →
      IsConnected (e.symm '' ((({0} : Set (ι → ℝ)) ×ˢ J) ×ˢ
        Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε)) := by
    intro J hJ hJc
    have hdom : IsConnected ((({0} : Set (ι → ℝ)) ×ˢ J) ×ˢ
        Metric.ball (0 : (fderiv ℝ Ψ x).ker) ε) :=
      ((isConnected_singleton (x := (0 : ι → ℝ))).prod hJc).prod
        ((convex_ball (0 : (fderiv ℝ Ψ x).ker) ε).isConnected
          ⟨0, Metric.mem_ball_self hε_pos⟩)
    refine hdom.image e.symm (e.continuousOn_symm.mono fun p hp ↦ ?_)
    exact (hB_sub ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1.1]; exact Metric.mem_ball_self hε_pos,
      hJ hp.1.2⟩, hp.2⟩).1
  refine ⟨Vx, e.symm ((0, ε / 2), 0), e.symm ((0, -(ε / 2)), 0), hVx_open,
    ⟨((0, 0), 0), ⟨⟨Metric.mem_ball_self hε_pos, Metric.mem_ball_self hε_pos⟩,
      Metric.mem_ball_self hε_pos⟩, by rw [← hex, e.left_inv hx_src]⟩,
    fun _ ⟨p, hpB, hp_eq⟩ ↦ hp_eq ▸ (hB_sub hpB).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP]; exact ⟨((0, ε / 2), 0), ⟨⟨rfl, by constructor <;> linarith⟩,
      Metric.mem_ball_self hε_pos⟩, rfl⟩
  · rw [hN]; exact ⟨((0, -(ε / 2)), 0), ⟨⟨rfl, by constructor <;> linarith⟩,
      Metric.mem_ball_self hε_pos⟩, rfl⟩
  · rw [hP]; exact hconn_img _ hIoo_pos_sub (isConnected_Ioo hε_pos)
  · rw [hN]; exact hconn_img _ hIoo_neg_sub (isConnected_Ioo (by linarith))
  · rw [hZ]; exact hconn_img _ hzero_sub isConnected_singleton

/-- **Hypersurface cutting lemma**: If $U = M \cap W$ is a connected open subset of a regular
level set $M = \Phi^{-1}(0) \subseteq \mathbb{R}^k$ and $S = \{x \in U : f(x) = 0\}$ is a
regular hypersurface in $U$ with at most $B$ connected components, then $U \setminus S$ has at most
$1 + B$ connected components. -/
private lemma cutting_lemma_connected_open {k B : ℕ} {ι : Type*} [Fintype ι]
    {Φ : (Fin k → ℝ) → (ι → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {M : Set (Fin k → ℝ)} (hM : M = {x | Φ x = 0})
    (hregM : ∀ x ∈ M, Surjective (fderiv ℝ Φ x))
    {W : Set (Fin k → ℝ)} (hW : IsOpen W)
    (hU_conn : IsConnected (M ∩ W))
    (hregS : ∀ x ∈ M ∩ W, f x = 0 →
      Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ (Φ y, f y)) x))
    (hSB : HasAtMostComponents {x ∈ M ∩ W | f x = 0} B) :
    HasAtMostComponents ((M ∩ W) \ {x ∈ M ∩ W | f x = 0}) (1 + B) := by
  classical
  let U : Set (Fin k → ℝ) := M ∩ W
  let S : Set (Fin k → ℝ) := {x ∈ U | f x = 0}
  let U' : Set (Fin k → ℝ) := U \ S
  have hU'_eq : U' = M ∩ (W ∩ {x | f x ≠ 0}) := by ext x; simp [U', U, S]; tauto
  have hW'_open : IsOpen (W ∩ {x | f x ≠ 0}) :=
    hW.inter (isOpen_ne_fun hf.continuous continuous_const)
  have hcomp_open : ∀ y ∈ U', ∃ O : Set (Fin k → ℝ), IsOpen O ∧ O ⊆ W ∧
      connectedComponentIn U' y = M ∩ O := by
    intro y hy
    rw [hU'_eq] at hy ⊢
    obtain ⟨O, hO_open, hO_sub, hO_eq⟩ :=
      exists_open_eq_connectedComponentIn_regular_level hΦ hM hregM hW'_open hy
    exact ⟨O, hO_open, hO_sub.trans Set.inter_subset_left, hO_eq⟩
  -- Choose slice charts at every `x : S`
  choose Vx_of yp_of ym_of hVx_open hVx_mem hVx_sub hyp_mem hym_mem hP_conn hN_conn hZ_conn
    using fun x : S ↦ exists_slice_nbhd_hypersurface hΦ hf hM hW x.2.1.1 x.2.1.2 x.2.2
      (hregS x.1 x.2.1 x.2.2)
  let compPlus : S → Set (Fin k → ℝ) := fun x ↦ connectedComponentIn U' (yp_of x)
  let compMinus : S → Set (Fin k → ℝ) := fun x ↦ connectedComponentIn U' (ym_of x)
  have hP_sub_comp : ∀ x : S, (M ∩ Vx_of x) ∩ {y | 0 < f y} ⊆ compPlus x := fun x ↦
    (hP_conn x).isPreconnected.subset_connectedComponentIn (hyp_mem x) fun y hy ↦
      ⟨⟨hy.1.1, hVx_sub x hy.1.2⟩, fun hs ↦ ne_of_gt hy.2 hs.2⟩
  have hN_sub_comp : ∀ x : S, (M ∩ Vx_of x) ∩ {y | f y < 0} ⊆ compMinus x := fun x ↦
    (hN_conn x).isPreconnected.subset_connectedComponentIn (hym_mem x) fun y hy ↦
      ⟨⟨hy.1.1, hVx_sub x hy.1.2⟩, fun hs ↦ ne_of_lt hy.2 hs.2⟩
  -- Local constancy of `compPlus` and `compMinus` on `S`
  have hloc_const : ∀ x y : S, y.1 ∈ Vx_of x →
      compPlus y = compPlus x ∧ compMinus y = compMinus x := by
    intro x y hyVx
    obtain ⟨V', yp', ym', _, _, hV'_sub, hyp', hym', _, _, _⟩ :=
      exists_slice_nbhd_hypersurface hΦ hf hM ((hVx_open x).inter (hVx_open y))
        y.2.1.1 ⟨hyVx, hVx_mem y⟩ y.2.2 (hregS y.1 y.2.1 y.2.2)
    have hyp'_x : yp' ∈ compPlus x :=
      hP_sub_comp x ⟨⟨hyp'.1.1, (hV'_sub hyp'.1.2).1⟩, hyp'.2⟩
    have hyp'_y : yp' ∈ compPlus y :=
      hP_sub_comp y ⟨⟨hyp'.1.1, (hV'_sub hyp'.1.2).2⟩, hyp'.2⟩
    have hym'_x : ym' ∈ compMinus x :=
      hN_sub_comp x ⟨⟨hym'.1.1, (hV'_sub hym'.1.2).1⟩, hym'.2⟩
    have hym'_y : ym' ∈ compMinus y :=
      hN_sub_comp y ⟨⟨hym'.1.1, (hV'_sub hym'.1.2).2⟩, hym'.2⟩
    exact ⟨(connectedComponentIn_eq hyp'_y).trans (connectedComponentIn_eq hyp'_x).symm,
      (connectedComponentIn_eq hym'_y).trans (connectedComponentIn_eq hym'_x).symm⟩
  -- Hence `compPlus` and `compMinus` are constant on every connected component of `S`
  have hconst_comp : ∀ x y : S, y.1 ∈ connectedComponentIn S x.1 →
      compPlus y = compPlus x ∧ compMinus y = compMinus x := by
    intro x y hyC
    let T : Set (Fin k → ℝ) := connectedComponentIn S x.1
    have hT_conn : IsPreconnected T := isPreconnected_connectedComponentIn
    let O_eq : Set (Fin k → ℝ) :=
      ⋃ z ∈ {z : S | compPlus z = compPlus x ∧ compMinus z = compMinus x}, Vx_of z
    let O_ne : Set (Fin k → ℝ) :=
      ⋃ z ∈ {z : S | ¬(compPlus z = compPlus x ∧ compMinus z = compMinus x)}, Vx_of z
    have hO_eq_open : IsOpen O_eq := isOpen_biUnion fun z _ ↦ hVx_open z
    have hO_ne_open : IsOpen O_ne := isOpen_biUnion fun z _ ↦ hVx_open z
    have hT_cov : T ⊆ O_eq ∪ O_ne := by
      intro w hw
      have hwS : w ∈ S := connectedComponentIn_subset S x.1 hw
      by_cases hp : compPlus ⟨w, hwS⟩ = compPlus x ∧ compMinus ⟨w, hwS⟩ = compMinus x
      · exact Or.inl (Set.mem_biUnion hp (hVx_mem ⟨w, hwS⟩))
      · exact Or.inr (Set.mem_biUnion hp (hVx_mem ⟨w, hwS⟩))
    have hT_disj : T ∩ (O_eq ∩ O_ne) = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hwT hw1 hw2
      have hwS : w ∈ S := connectedComponentIn_subset S x.1 hwT
      obtain ⟨z₁, hz₁, hwz₁⟩ := Set.mem_iUnion₂.mp hw1
      obtain ⟨z₂, hz₂, hwz₂⟩ := Set.mem_iUnion₂.mp hw2
      have h1 := hloc_const z₁ ⟨w, hwS⟩ hwz₁
      have h2 := hloc_const z₂ ⟨w, hwS⟩ hwz₂
      exact hz₂ ⟨h2.1.symm.trans (h1.1.trans hz₁.1), h2.2.symm.trans (h1.2.trans hz₁.2)⟩
    have hx_in : x.1 ∈ T ∩ O_eq :=
      ⟨mem_connectedComponentIn x.2, Set.mem_biUnion ⟨rfl, rfl⟩ (hVx_mem x)⟩
    have hT_sub_eq : T ⊆ O_eq := by
      intro w hw
      rcases hT_cov hw with h1 | h2
      · exact h1
      · have hne_inter := hT_conn O_eq O_ne hO_eq_open hO_ne_open hT_cov
          ⟨x.1, hx_in⟩ ⟨w, hw, h2⟩
        obtain ⟨z, hzT, hz1, hz2⟩ := hne_inter
        have : z ∈ T ∩ (O_eq ∩ O_ne) := ⟨hzT, hz1, hz2⟩
        rw [hT_disj] at this
        exact this.elim
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hT_sub_eq hyC)
    have h := hloc_const z y hyz
    exact ⟨h.1.trans hz.1, h.2.trans hz.2⟩
  -- Finite set of components of `S` yields `≤ B` edges on the components of `U'`
  obtain ⟨𝒯, h𝒯_card, h𝒯_rep, h𝒯_mem⟩ := exists_finset_components_of_hasAtMost hSB
  let t := 𝒯.card
  let e𝒯 : Fin t ≃ 𝒯 := (Fintype.equivFinOfCardEq (by simp [t])).symm
  have hrep𝒯 : ∀ i : Fin t, ∃ x : S, (e𝒯 i).1 = connectedComponentIn S x.1 := fun i ↦ by
    obtain ⟨x, hxS, hx_eq⟩ := h𝒯_rep (e𝒯 i).1 (e𝒯 i).2
    exact ⟨⟨x, hxS⟩, hx_eq⟩
  choose s_of hs_eq using hrep𝒯
  let E : Fin t → Set (Fin k → ℝ) × Set (Fin k → ℝ) := fun i ↦
    (compPlus (s_of i), compMinus (s_of i))
  let R : Set (Fin k → ℝ) → Set (Fin k → ℝ) → Prop :=
    Relation.EqvGen (fun C₁ C₂ ↦ ∃ i : Fin t, C₁ = (E i).1 ∧ C₂ = (E i).2)
  -- For EVERY `x : S`, `R (compPlus x) (compMinus x)` holds via the component of `x` in `𝒯`
  have hS_rel : ∀ x : S, R (compPlus x) (compMinus x) := by
    intro x
    let C := connectedComponentIn S x.1
    have hC_mem : C ∈ 𝒯 := h𝒯_mem x.1 x.2
    let i : Fin t := e𝒯.symm ⟨C, hC_mem⟩
    have hi_eq : (e𝒯 i).1 = C := by simp [i]
    have hx_in : x.1 ∈ connectedComponentIn S (s_of i).1 := by
      rw [← hs_eq i, hi_eq]; exact mem_connectedComponentIn x.2
    have hpm := hconst_comp (s_of i) x hx_in
    rw [hpm.1, hpm.2]
    exact Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩
  -- Prove that ANY two points `y₁, y₂ ∈ U'` have `R`-equivalent components in `U'`
  have hall_R : ∀ y₁ ∈ U', ∀ y₂ ∈ U',
      R (connectedComponentIn U' y₁) (connectedComponentIn U' y₂) := by
    intro y₁ hy₁ y₂ hy₂
    let C₀ := connectedComponentIn U' y₁
    let A : Set (Set (Fin k → ℝ)) := {C | R C C₀}
    -- Build open sets `O₁, O₂ ⊆ ℝ^k` separating `U` into `{R · C₀}` and `{¬ R · C₀}`
    have hO_of : ∀ y : U', ∃ O : Set (Fin k → ℝ), IsOpen O ∧ O ⊆ W ∧
        connectedComponentIn U' y.1 = M ∩ O := fun y ↦ hcomp_open y.1 y.2
    choose O_comp hO_comp_open hO_comp_sub hO_comp_eq using hO_of
    let O₁ : Set (Fin k → ℝ) :=
      (⋃ y ∈ {y : U' | connectedComponentIn U' y.1 ∈ A}, O_comp y) ∪
      (⋃ x ∈ {x : S | compPlus x ∈ A}, Vx_of x)
    let O₂ : Set (Fin k → ℝ) :=
      (⋃ y ∈ {y : U' | connectedComponentIn U' y.1 ∉ A}, O_comp y) ∪
      (⋃ x ∈ {x : S | compPlus x ∉ A}, Vx_of x)
    have hO₁_open : IsOpen O₁ :=
      (isOpen_biUnion fun y _ ↦ hO_comp_open y).union (isOpen_biUnion fun x _ ↦ hVx_open x)
    have hO₂_open : IsOpen O₂ :=
      (isOpen_biUnion fun y _ ↦ hO_comp_open y).union (isOpen_biUnion fun x _ ↦ hVx_open x)
    have hU_cov : U ⊆ O₁ ∪ O₂ := by
      intro z hzU
      by_cases hzS : z ∈ S
      · by_cases hA : compPlus ⟨z, hzS⟩ ∈ A
        · exact Or.inl (Or.inr (Set.mem_biUnion hA (hVx_mem ⟨z, hzS⟩)))
        · exact Or.inr (Or.inr (Set.mem_biUnion hA (hVx_mem ⟨z, hzS⟩)))
      · have hzU' : z ∈ U' := ⟨hzU, hzS⟩
        have hzO : z ∈ O_comp ⟨z, hzU'⟩ := by
          have : z ∈ M ∩ O_comp ⟨z, hzU'⟩ := by
            rw [← hO_comp_eq ⟨z, hzU'⟩]; exact mem_connectedComponentIn hzU'
          exact this.2
        by_cases hA : connectedComponentIn U' z ∈ A
        · exact Or.inl (Or.inl (Set.mem_biUnion hA hzO))
        · exact Or.inr (Or.inl (Set.mem_biUnion hA hzO))
    -- Show `U ∩ O₁` and `U ∩ O₂` are disjoint!
    have hO₁_mem : ∀ z ∈ U, z ∈ O₁ →
        (∀ hz : z ∈ U', connectedComponentIn U' z ∈ A) ∧
        (∀ hz : z ∈ S, compPlus ⟨z, hz⟩ ∈ A) := by
      intro z hzU hzO₁
      rcases hzO₁ with h1 | h2
      · obtain ⟨y, hyA, hzOy⟩ := Set.mem_iUnion₂.mp h1
        have hzCy : z ∈ connectedComponentIn U' y.1 := by
          rw [hO_comp_eq y]; exact ⟨hzU.1, hzOy⟩
        have hzU' : z ∈ U' := connectedComponentIn_subset U' y.1 hzCy
        refine ⟨fun _ ↦ by rwa [← connectedComponentIn_eq hzCy], fun hzS ↦ (hzU'.2 hzS).elim⟩
      · obtain ⟨x, hxA, hzVx⟩ := Set.mem_iUnion₂.mp h2
        refine ⟨fun hzU' ↦ ?_, fun hzS ↦ by rw [(hloc_const x ⟨z, hzS⟩ hzVx).1]; exact hxA⟩
        have hfne : f z ≠ 0 := fun hf0 ↦ hzU'.2 ⟨hzU, hf0⟩
        rcases lt_or_gt_of_ne hfne with hneg | hpos
        · have hz_in : z ∈ compMinus x := hN_sub_comp x ⟨⟨hzU.1, hzVx⟩, hneg⟩
          rw [← connectedComponentIn_eq hz_in]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hS_rel x)) hxA
        · have hz_in : z ∈ compPlus x := hP_sub_comp x ⟨⟨hzU.1, hzVx⟩, hpos⟩
          rw [← connectedComponentIn_eq hz_in]
          exact hxA
    have hO₂_mem : ∀ z ∈ U, z ∈ O₂ →
        (∀ hz : z ∈ U', connectedComponentIn U' z ∉ A) ∧
        (∀ hz : z ∈ S, compPlus ⟨z, hz⟩ ∉ A) := by
      intro z hzU hzO₂
      rcases hzO₂ with h1 | h2
      · obtain ⟨y, hyA, hzOy⟩ := Set.mem_iUnion₂.mp h1
        have hzCy : z ∈ connectedComponentIn U' y.1 := by
          rw [hO_comp_eq y]; exact ⟨hzU.1, hzOy⟩
        have hzU' : z ∈ U' := connectedComponentIn_subset U' y.1 hzCy
        refine ⟨fun _ ↦ by rwa [← connectedComponentIn_eq hzCy], fun hzS ↦ (hzU'.2 hzS).elim⟩
      · obtain ⟨x, hxA, hzVx⟩ := Set.mem_iUnion₂.mp h2
        refine ⟨fun hzU' ↦ ?_, fun hzS ↦ by rw [(hloc_const x ⟨z, hzS⟩ hzVx).1]; exact hxA⟩
        have hfne : f z ≠ 0 := fun hf0 ↦ hzU'.2 ⟨hzU, hf0⟩
        rcases lt_or_gt_of_ne hfne with hneg | hpos
        · have hz_in : z ∈ compMinus x := hN_sub_comp x ⟨⟨hzU.1, hzVx⟩, hneg⟩
          rw [← connectedComponentIn_eq hz_in]
          intro hA
          exact hxA (Relation.EqvGen.trans _ _ _ (hS_rel x) hA)
        · have hz_in : z ∈ compPlus x := hP_sub_comp x ⟨⟨hzU.1, hzVx⟩, hpos⟩
          rw [← connectedComponentIn_eq hz_in]
          exact hxA
    by_contra hnotR
    have hy₁_in : y₁ ∈ U ∩ O₁ := by
      have hmem1 : (⟨y₁, hy₁⟩ : U') ∈ {y : U' | connectedComponentIn U' y.1 ∈ A} :=
        Relation.EqvGen.refl C₀
      refine ⟨hy₁.1, Or.inl (Set.mem_biUnion hmem1 ?_)⟩
      have : y₁ ∈ M ∩ O_comp ⟨y₁, hy₁⟩ := by
        rw [← hO_comp_eq ⟨y₁, hy₁⟩]; exact mem_connectedComponentIn hy₁
      exact this.2
    have hy₂_in : y₂ ∈ U ∩ O₂ := by
      have hmem2 : (⟨y₂, hy₂⟩ : U') ∈ {y : U' | connectedComponentIn U' y.1 ∉ A} :=
        fun h ↦ hnotR (Relation.EqvGen.symm _ _ h)
      refine ⟨hy₂.1, Or.inl (Set.mem_biUnion hmem2 ?_)⟩
      have : y₂ ∈ M ∩ O_comp ⟨y₂, hy₂⟩ := by
        rw [← hO_comp_eq ⟨y₂, hy₂⟩]; exact mem_connectedComponentIn hy₂
      exact this.2
    obtain ⟨z, hzU, hz1, hz2⟩ :=
      hU_conn.isPreconnected O₁ O₂ hO₁_open hO₂_open hU_cov ⟨y₁, hy₁_in⟩ ⟨y₂, hy₂_in⟩
    by_cases hzS : z ∈ S
    · exact (hO₂_mem z hzU hz2).2 hzS ((hO₁_mem z hzU hz1).2 hzS)
    · exact (hO₂_mem z hzU hz2).1 ⟨hzU, hzS⟩ ((hO₁_mem z hzU hz1).1 ⟨hzU, hzS⟩)
  -- Conclude `n ≤ 1 + t ≤ 1 + B` via `card_eqvClass_le_succ_edges`
  intro n v hv hdist
  let F : Finset (Set (Fin k → ℝ)) :=
    Finset.univ.image (fun a : Fin n ↦ connectedComponentIn U' (v a))
  have hF_card : F.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
      by_contra hne; exact hdist a b hne hab), Finset.card_univ, Fintype.card_fin]
  have hF_eqv : ∀ C₁ ∈ F, ∀ C₂ ∈ F, R C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp hC₂
    exact hall_R (v a₁) (hv a₁) (v a₂) (hv a₂)
  have hle := card_eqvClass_le_succ_edges F t E hF_eqv
  omega

/-- General hypersurface cutting lemma on an open subset `X = M ∩ W` of a regular level set `M`:
if `X` has at most `B₁` connected components and `S = {x ∈ X | f x = 0}` has at most `B₂` connected
components, then `X \ S` has at most `B₁ + B₂` connected components. -/
private lemma hasAtMostComponents_sdiff_hypersurface {k B₁ B₂ : ℕ} {ι : Type*} [Fintype ι]
    {Φ : (Fin k → ℝ) → (ι → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {M : Set (Fin k → ℝ)} (hM : M = {x | Φ x = 0})
    (hregM : ∀ x ∈ M, Surjective (fderiv ℝ Φ x))
    {W : Set (Fin k → ℝ)} (hW : IsOpen W)
    (hregS : ∀ x ∈ M ∩ W, f x = 0 →
      Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ (Φ y, f y)) x))
    (hB₁ : HasAtMostComponents (M ∩ W) B₁)
    (hB₂ : HasAtMostComponents {x ∈ M ∩ W | f x = 0} B₂) :
    HasAtMostComponents ((M ∩ W) \ {x ∈ M ∩ W | f x = 0}) (B₁ + B₂) := by
  classical
  let X : Set (Fin k → ℝ) := M ∩ W
  let S : Set (Fin k → ℝ) := {x ∈ X | f x = 0}
  obtain ⟨𝒞, h𝒞_card, h𝒞_rep, h𝒞_mem⟩ := exists_finset_components_of_hasAtMost hB₁
  obtain ⟨𝒯, h𝒯_card, h𝒯_rep, h𝒯_mem⟩ := exists_finset_components_of_hasAtMost hB₂
  -- Every component `T ∈ 𝒯` of `S` is connected in `X`, hence contained in a unique `C ∈ 𝒞`
  let sub𝒯 : Set (Fin k → ℝ) → Finset (Set (Fin k → ℝ)) := fun C ↦
    𝒯.filter (fun T ↦ T ⊆ C)
  have h𝒯_part : ∑ C ∈ 𝒞, (sub𝒯 C).card ≤ 𝒯.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun C _ ↦ Finset.filter_subset _ _)
    · intro C₁ hC₁ C₂ hC₂ hne
      change Disjoint (sub𝒯 C₁) (sub𝒯 C₂)
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      obtain ⟨x, hxS, hx_eq⟩ := h𝒯_rep T (Finset.mem_filter.mp hT₁).1
      have hx1 : x ∈ C₁ := (Finset.mem_filter.mp hT₁).2 (hx_eq ▸ mem_connectedComponentIn hxS)
      have hx2 : x ∈ C₂ := (Finset.mem_filter.mp hT₂).2 (hx_eq ▸ mem_connectedComponentIn hxS)
      obtain ⟨y₁, hy₁, rfl⟩ := h𝒞_rep C₁ hC₁
      obtain ⟨y₂, hy₂, rfl⟩ := h𝒞_rep C₂ hC₂
      exact hne ((connectedComponentIn_eq hx1).trans (connectedComponentIn_eq hx2).symm)
  -- For each `C ∈ 𝒞`, `C \ S` has at most `1 + (sub𝒯 C).card` connected components
  have hC_bound : ∀ C ∈ 𝒞, HasAtMostComponents (C \ {x ∈ C | f x = 0}) (1 + (sub𝒯 C).card) := by
    intro C hC
    obtain ⟨y, hyX, rfl⟩ := h𝒞_rep C hC
    obtain ⟨O, hO_open, hO_sub, hO_eq⟩ :=
      exists_open_eq_connectedComponentIn_regular_level hΦ hM hregM hW hyX
    have hC_conn : IsConnected (M ∩ O) := by
      rw [← hO_eq]
      exact ⟨⟨y, mem_connectedComponentIn hyX⟩, isPreconnected_connectedComponentIn⟩
    have hreg_O : ∀ x ∈ M ∩ O, f x = 0 →
        Surjective (fderiv ℝ (fun z : Fin k → ℝ ↦ (Φ z, f z)) x) :=
      fun x hx hf0 ↦ hregS x ⟨hx.1, hO_sub hx.2⟩ hf0
    have hS_sub : HasAtMostComponents {x ∈ M ∩ O | f x =
      0} (sub𝒯 (connectedComponentIn X y)).card := by
      intro m w hw hdist
      have hwS : ∀ a, w a ∈ S := fun a ↦ ⟨⟨(hw a).1.1, hO_sub (hw a).1.2⟩, (hw a).2⟩
      have hmap : ∀ a, connectedComponentIn S (w a) ∈ sub𝒯 (connectedComponentIn X y) := by
        intro a
        refine Finset.mem_filter.mpr ⟨h𝒯_mem (w a) (hwS a), ?_⟩
        have hsubX : connectedComponentIn S (w a) ⊆ X :=
          (connectedComponentIn_subset S (w a)).trans (fun _ hz ↦ hz.1)
        have hwa_in : w a ∈ connectedComponentIn X y := hO_eq ▸ (hw a).1
        rw [connectedComponentIn_eq hwa_in]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hwS a)) hsubX
      have hinj : Injective (fun a : Fin m ↦ connectedComponentIn S (w a)) := by
        intro a b hab
        by_contra hne
        apply hdist a b hne
        have hwb : w b ∈ connectedComponentIn S (w a) := by
          rw [show connectedComponentIn S (w a) = connectedComponentIn S (w b) from hab]
          exact mem_connectedComponentIn (hwS b)
        have hsub_MO : connectedComponentIn S (w a) ⊆ {x ∈ M ∩ O | f x = 0} := by
          intro z hz
          have hzS : z ∈ S := connectedComponentIn_subset S (w a) hz
          have hzC : z ∈ connectedComponentIn X y := (Finset.mem_filter.mp (hmap a)).2 hz
          exact ⟨hO_eq ▸ hzC, hzS.2⟩
        have hinc := isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hwS a)) hsub_MO
        exact connectedComponentIn_eq (hinc hwb)
      calc m = (Finset.univ.image (fun a : Fin m ↦ connectedComponentIn S (w a))).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (sub𝒯 (connectedComponentIn X y)).card :=
              Finset.card_le_card fun T hT ↦ by
                obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT; exact hmap a
    rw [hO_eq] at hS_sub ⊢
    exact cutting_lemma_connected_open hΦ hf hM hregM hO_open hC_conn hreg_O hS_sub
  -- Sum over `C ∈ 𝒞` to bound `X \ S`
  intro n v hv hdist
  have hvC : ∀ a : Fin n, connectedComponentIn X (v a) ∈ 𝒞 := fun a ↦ h𝒞_mem (v a) (hv a).1
  let fiber : Set (Fin k → ℝ) → Finset (Fin n) := fun C ↦
    Finset.univ.filter fun a ↦ connectedComponentIn X (v a) = C
  have hfib_sum : ∑ C ∈ 𝒞, (fiber C).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
      (t := 𝒞) (g := fun a ↦ connectedComponentIn X (v a))
    have h2 : (Finset.univ.filter fun a : Fin n ↦ connectedComponentIn X (v a) ∈ 𝒞) =
      Finset.univ := by
      ext a; simp [hvC a]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hfib_le : ∀ C ∈ 𝒞, (fiber C).card ≤ 1 + (sub𝒯 C).card := by
    intro C hC
    let m := (fiber C).card
    let e : Fin m ≃ fiber C := (Fintype.equivFinOfCardEq (by simp [m])).symm
    refine hC_bound C hC m (fun i ↦ v (e i).1) ?_ ?_
    · intro i
      set ai := (e i).1
      have ha : connectedComponentIn X (v ai) = C := (Finset.mem_filter.mp (e i).2).2
      have hmemC : v ai ∈ C := ha ▸ mem_connectedComponentIn (hv ai).1
      exact ⟨hmemC, fun hmem ↦ (hv ai).2 ⟨(hv ai).1, hmem.2⟩⟩
    · intro i j hij heq
      apply hdist (e i).1 (e j).1 (fun h ↦ hij (e.injective (Subtype.ext h)))
      have hsub : C \ {x ∈ C | f x = 0} ⊆ X \ S := by
        intro z hz
        obtain ⟨y, hyX, rfl⟩ := h𝒞_rep C hC
        have hzX : z ∈ X := connectedComponentIn_subset X y hz.1
        exact ⟨hzX, fun hS ↦ hz.2 ⟨hz.1, hS.2⟩⟩
      have hvj : v (e j).1 ∈ connectedComponentIn (C \ {x ∈ C | f x = 0}) (v (e i).1) := by
        rw [heq]; refine mem_connectedComponentIn ?_
        set aj := (e j).1
        have ha : connectedComponentIn X (v aj) = C := (Finset.mem_filter.mp (e j).2).2
        have hmemC : v aj ∈ C := ha ▸ mem_connectedComponentIn (hv aj).1
        exact ⟨hmemC, fun hm ↦ (hv aj).2 ⟨(hv aj).1, hm.2⟩⟩
      have hvi_in : v (e i).1 ∈ C \ {x ∈ C | f x = 0} := by
        set ai := (e i).1
        have ha : connectedComponentIn X (v ai) = C := (Finset.mem_filter.mp (e i).2).2
        have hmemC : v ai ∈ C := ha ▸ mem_connectedComponentIn (hv ai).1
        exact ⟨hmemC, fun hm ↦ (hv ai).2 ⟨(hv ai).1, hm.2⟩⟩
      have hinc := isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hvi_in)
        ((connectedComponentIn_subset _ _).trans hsub)
      exact connectedComponentIn_eq (hinc hvj)
  calc n = ∑ C ∈ 𝒞, (fiber C).card := hfib_sum.symm
    _ ≤ ∑ C ∈ 𝒞, (1 + (sub𝒯 C).card) := Finset.sum_le_sum hfib_le
    _ = 𝒞.card + ∑ C ∈ 𝒞, (sub𝒯 C).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ B₁ + B₂ := Nat.add_le_add h𝒞_card (h𝒯_part.trans h𝒯_card)

/-! ### Simultaneous Sard General-Position Perturbation -/

private lemma contDiff_mvPoly_real {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin k → ℝ ↦ MvPolynomial.aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin k → ℝ ↦ x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul hproj

/-- Simultaneous Sard theorem for finitely many polynomials: inside any open box `(0, δ₀)^m`,
there exists a shift vector `c` such that for EVERY subset `I ⊆ Fin m`, `(c_i)_{i ∈ I}` is a
regular value of `x ↦ (p_i(x))_{i ∈ I}`. -/
private lemma exists_generic_shifts {k m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ c : Fin m → ℝ,
      (∀ i, c i ∈ Set.Ioo 0 δ₀) ∧
      ∀ (I : Finset (Fin m)) (x : Fin k → ℝ),
        (∀ i ∈ I, MvPolynomial.aeval x (p i) = c i) →
        Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ fun i : I ↦ MvPolynomial.aeval y (p i.1)) x) := by
  classical
  let BadI : Finset (Fin m) → Set (Fin m → ℝ) := fun I ↦
    let Φ : (Fin k → ℝ) → ({i : Fin m // i ∈ I} → ℝ) := fun y i ↦ MvPolynomial.aeval y (p i.1)
    {c : Fin m → ℝ | (fun i : {i : Fin m // i ∈ I} ↦ c i.1) ∈
      Φ '' {x | ¬ Surjective (fderiv ℝ Φ x)}}
  have hBadI_null : ∀ I : Finset (Fin m), volume (BadI I) = 0 := by
    intro I
    let pI : Fin m → Prop := fun i ↦ i ∈ I
    let : Fintype {i : Fin m // pI i} := Subtype.fintype pI
    let Φ : (Fin k → ℝ) → ({i : Fin m // pI i} → ℝ) := fun y i ↦ MvPolynomial.aeval y (p i.1)
    have hΦ_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) Φ :=
      contDiff_pi.mpr fun i ↦ contDiff_mvPoly_real (p i.1)
    let Crit : Set ({i : Fin m // pI i} → ℝ) := Φ '' {x | ¬ Surjective (fderiv ℝ Φ x)}
    have hCrit_null : (volume : Measure ({i : Fin m // pI i} → ℝ)) Crit = 0 :=
      ContDiff.addHaar_image_criticalPoints_eq_zero volume hΦ_cd le_top
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) pI
    have hmp := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) pI
    have hpre : BadI I = e ⁻¹' (Crit ×ˢ (Set.univ : Set ({i : Fin m // ¬ pI i} → ℝ))) := by
      ext c; simp [BadI, Crit, Φ, e, pI, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
      hCrit_null, zero_mul]
  let Bad : Set (Fin m → ℝ) := ⋃ I : Finset (Fin m), BadI I
  have hBad_null : volume Bad = 0 := measure_iUnion_null hBadI_null
  let Box : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioo 0 δ₀)
  have hBox_pos : 0 < volume Box := by
    have hvol : volume Box = ∏ _i : Fin m, ENNReal.ofReal (δ₀ - 0) := Real.volume_pi_Ioo
    rw [hvol, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
      rw [sub_zero]; exact (ENNReal.ofReal_pos.mpr hδ₀).ne'
  have hne : (Box \ Bad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact (not_le_of_gt hBox_pos) ((measure_mono hempty).trans_eq hBad_null)
  obtain ⟨c, hcBox, hcNotBad⟩ := hne
  refine ⟨c, fun i ↦ hcBox i (Set.mem_univ i), fun I x hx ↦ ?_⟩
  by_contra hnotSurj
  exact hcNotBad (Set.mem_iUnion.mpr ⟨I, x, hnotSurj, funext fun i ↦ hx i.1 i.2⟩)

/-! ### Warren's Sign-Pattern Bound and Pseudo-Dimension of Polynomial Families -/

/-- Inductive Pascal-triangle component bound for regular polynomial arrangements:
given `q : Fin m → MvPolynomial (Fin k) ℝ` of degree `≤ d` in general position (`hq_reg`),
`{x | ∀ i, q_i(x) ≠ 0}` has at most `∑_{j=0}^k \binom{m}{j} (2d)^k` connected components. -/
private lemma warren_components_regular_arrangement {k m d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (q : Fin m → MvPolynomial (Fin k) ℝ) (hq_deg : ∀ i, (q i).totalDegree ≤ d)
    (hq_reg : ∀ (I : Finset (Fin m)) (x : Fin k → ℝ),
      (∀ i ∈ I, MvPolynomial.aeval x (q i) = 0) →
      Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ fun i : I ↦ MvPolynomial.aeval y (q i.1)) x)) :
    HasAtMostComponents {x : Fin k → ℝ | ∀ i : Fin m, MvPolynomial.aeval x (q i) ≠ 0}
      ((∑ j ∈ Finset.range (k + 1), m.choose j) * (2 * d) ^ k) := by
  classical
  let MI : Finset (Fin m) → Set (Fin k → ℝ) := fun I ↦
    {x | ∀ i ∈ I, MvPolynomial.aeval x (q i) = 0}
  let Wr : ℕ → Set (Fin k → ℝ) := fun r ↦
    {x | ∀ j : Fin m, j.1 < r → MvPolynomial.aeval x (q j) ≠ 0}
  have hWr_open : ∀ r : ℕ, IsOpen (Wr r) := by
    intro r
    have heq : Wr r = ⋂ j ∈ (Finset.univ.filter fun j : Fin m ↦ j.1 < r),
        {x : Fin k → ℝ | MvPolynomial.aeval x (q j) ≠ 0} := by
      ext x; simp [Wr]
    rw [heq]
    exact isOpen_biInter_finset fun j _ ↦
      isOpen_ne_fun (contDiff_mvPoly_real (q j)).continuous continuous_const
  let bnd : Finset (Fin m) → ℕ := fun J ↦ if J.card ≤ k then (2 * d) ^ k else 0
  have hrec : ∀ (r : ℕ) (hr : r ≤ m) (I : Finset (Fin m)),
      (∀ i ∈ I, r ≤ i.1) →
      HasAtMostComponents (MI I ∩ Wr r)
        (∑ J ∈ (Finset.univ.filter fun j : Fin m ↦ j.1 < r).powerset, bnd (I ∪ J)) := by
    intro r
    induction r with
    | zero =>
      intro _ I _
      have hW0 : Wr 0 = Set.univ := by ext x; simp [Wr]
      have hpow0 : (Finset.univ.filter fun j : Fin m ↦ j.1 < 0).powerset = {∅} := by
        ext J; simp
      rw [hW0, Set.inter_univ, hpow0, Finset.sum_singleton, Finset.union_empty]
      by_cases hIk : I.card ≤ k
      · simp only [bnd, hIk, ↓reduceIte]
        intro n v hv hdist
        let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (by simp)).symm
        let pI : Fin I.card → MvPolynomial (Fin k) ℝ := fun t ↦ q (eI t).1
        have hMI_eq : MI I = {x : Fin k →
          ℝ | ∀ t : Fin I.card, MvPolynomial.aeval x (pI t) = 0} := by
          ext x; simp only [MI, Set.mem_ofPred_eq, pI]
          constructor
          · intro h t; exact h (eI t).1 (eI t).2
          · intro h i hi; exact h (eI.symm ⟨i, hi⟩) |> fun ht ↦ by simpa using ht
        rw [hMI_eq] at hv hdist
        exact milnor_thom_connectedComponents_le hk hd pI (fun t ↦ hq_deg (eI t).1) v hv hdist
      · simp only [bnd, hIk, ↓reduceIte]
        have hempty : MI I = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          have hsurj := hq_reg I x hx
          have hle := LinearMap.finrank_le_finrank_of_surjective
            (f := (fderiv ℝ (fun y : Fin k → ℝ ↦ fun i : I ↦ MvPolynomial.aeval y (q i.1)) x :
              (Fin k → ℝ) →ₗ[ℝ] (I → ℝ))) hsurj
          simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hle
          omega
        rw [hempty]
        exact hasAtMostComponents_empty
    | succ r ih =>
      intro hr I hI_ge
      let jr : Fin m := ⟨r, hr⟩
      have hjr_notI : jr ∉ I := fun hmem ↦ by
        have h1 : r + 1 ≤ jr.1 := hI_ge jr hmem
        change r + 1 ≤ r at h1
        omega
      have hI_ge_r : ∀ i ∈ I, r ≤ i.1 := fun i hi ↦ Nat.le_of_succ_le (hI_ge i hi)
      have hI'_ge_r : ∀ i ∈ insert jr I, r ≤ i.1 := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmem
        · exact le_rfl
        · exact hI_ge_r i hmem
      have hB₁ := ih (Nat.le_of_succ_le hr) I hI_ge_r
      have hB₂ := ih (Nat.le_of_succ_le hr) (insert jr I) hI'_ge_r
      let Φ : (Fin k → ℝ) → (I → ℝ) := fun y i ↦ MvPolynomial.aeval y (q i.1)
      let f : (Fin k → ℝ) → ℝ := fun y ↦ MvPolynomial.aeval y (q jr)
      have hΦ_cd : ContDiff ℝ 1 Φ :=
        (contDiff_pi.mpr fun i : I ↦ contDiff_mvPoly_real (q i.1)).of_le le_top
      have hf_cd : ContDiff ℝ 1 f := (contDiff_mvPoly_real (q jr)).of_le le_top
      have hM_eq : MI I = {x | Φ x = 0} := by
        ext x; simp [MI, Φ, funext_iff]
      have hS_eq : {x ∈ MI I ∩ Wr r | f x = 0} = MI (insert jr I) ∩ Wr r := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MI, f, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hxI, hxW⟩, hxjr⟩
          refine ⟨fun i hi ↦ ?_, hxW⟩
          rcases hi with rfl | hmem
          · exact hxjr
          · exact hxI i hmem
        · rintro ⟨hx, hxW⟩
          exact ⟨⟨fun i hi ↦ hx i (Or.inr hi), hxW⟩, hx jr (Or.inl rfl)⟩
      have hDiff_eq : (MI I ∩ Wr r) \ {x ∈ MI I ∩ Wr r | f x = 0} = MI I ∩ Wr (r + 1) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Wr, f]
        constructor
        · rintro ⟨⟨hxI, hxW⟩, hnot⟩
          refine ⟨hxI, fun j hj ↦ ?_⟩
          by_cases hjr : j.1 < r
          · exact hxW j hjr
          · have hjeq : j = jr := Fin.ext (by simp [jr]; omega)
            rw [hjeq]
            intro h0; exact hnot ⟨⟨hxI, hxW⟩, h0⟩
        · rintro ⟨hxI, hxW⟩
          refine ⟨⟨hxI, fun j hj ↦ hxW j (Nat.lt_succ_of_lt hj)⟩, ?_⟩
          rintro ⟨_, h0⟩
          exact hxW jr (Nat.lt_succ_self r) h0
      have hregS : ∀ x ∈ MI I ∩ Wr r, f x = 0 →
          Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ (Φ y, f y)) x) := by
        intro x hx hf0
        have hxIns : ∀ i ∈ insert jr I, MvPolynomial.aeval x (q i) = 0 := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hmem
          · exact hf0
          · exact hx.1 i hmem
        have hsurj := hq_reg (insert jr I) x hxIns
        let eIns : (↥(insert jr I) → ℝ) ≃L[ℝ] ((↥I → ℝ) × ℝ) :=
          { toFun := fun g ↦ (fun i : I ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
              g ⟨jr, Finset.mem_insert_self jr I⟩)
            invFun := fun p i ↦ if h : i.1 = jr then p.2 else
              p.1 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
            left_inv := fun g ↦ by
              ext ⟨i, hi⟩
              by_cases h : i = jr
              · subst h; simp
              · simp [h]
            right_inv := fun p ↦ by
              refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (by simp)
              have hne : i ≠ jr := fun heq ↦ hjr_notI (heq ▸ hi)
              simp [hne]
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            continuous_toFun := by fun_prop
            continuous_invFun := continuous_pi fun ⟨i, hi⟩ ↦ by
              by_cases h : i = jr
              · simp only [h, ↓reduceDIte]; exact continuous_snd
              · simp only [h, ↓reduceDIte]; exact (continuous_apply _).comp continuous_fst }
        have hcomp : (fun y : Fin k → ℝ ↦ (Φ y, f y)) =
            eIns ∘ (fun y : Fin k → ℝ ↦ fun i : ↥(insert jr I) ↦
              MvPolynomial.aeval y (q i.1)) := by
          ext y i <;> rfl
        have hcd_ins : ContDiff ℝ (⊤ : WithTop ℕ∞)
            (fun y : Fin k → ℝ ↦ fun i : ↥(insert jr I) ↦ MvPolynomial.aeval y (q i.1)) :=
          contDiff_pi.mpr fun i ↦ contDiff_mvPoly_real (q i.1)
        have hd : HasFDerivAt (fun y : Fin k → ℝ ↦ (Φ y, f y))
            (eIns.toContinuousLinearMap.comp
              (fderiv ℝ (fun y : Fin k →
                ℝ ↦ fun i : ↥(insert jr I) ↦ MvPolynomial.aeval y (q i.1)) x)) x := by
          rw [hcomp]
          exact eIns.hasFDerivAt.comp x (hcd_ins.differentiable (by simp) x).hasFDerivAt
        rw [hd.fderiv]
        exact eIns.surjective.comp hsurj
      have hcut := hasAtMostComponents_sdiff_hypersurface hΦ_cd hf_cd hM_eq
        (fun x hx ↦ hq_reg I x hx) (hWr_open r) hregS hB₁ (hS_eq ▸ hB₂)
      rw [hDiff_eq] at hcut
      let S_r : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < r
      have hS_succ : (Finset.univ.filter fun j : Fin m ↦ j.1 < r + 1) = insert jr S_r := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_r,
          Fin.ext_iff, jr]
        omega
      have hjr_notSr : jr ∉ S_r := by simp [S_r, jr]
      have hsum_eq :
          (∑ J ∈ S_r.powerset, bnd (I ∪ J)) + (∑ J ∈ S_r.powerset, bnd (insert jr I ∪ J)) =
            ∑ J ∈ (insert jr S_r).powerset, bnd (I ∪ J) := by
        rw [Finset.powerset_insert, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [Finset.insert_union, Finset.union_insert]
          · intro J₁ hJ₁ J₂ hJ₂ heq
            have h1 : jr ∉ J₁ := fun hm ↦ hjr_notSr (Finset.mem_powerset.mp hJ₁ hm)
            have h2 : jr ∉ J₂ := fun hm ↦ hjr_notSr (Finset.mem_powerset.mp hJ₂ hm)
            have := congrArg (fun s ↦ s.erase jr) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro J hJ₁ hJ₂
          obtain ⟨J', _, rfl⟩ := Finset.mem_image.mp hJ₂
          exact hjr_notSr (Finset.mem_powerset.mp hJ₁ (Finset.mem_insert_self jr J'))
      rw [hS_succ, ← hsum_eq]
      exact hcut
  have hfull := hrec m le_rfl ∅ (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hMI0 : MI ∅ = Set.univ := by ext x; simp [MI]
  have hWm : Wr m = {x : Fin k → ℝ | ∀ i : Fin m, MvPolynomial.aeval x (q i) ≠ 0} := by
    ext x; simp [Wr]
  have hFilt_m : (Finset.univ.filter fun j : Fin m ↦ j.1 < m) = Finset.univ := by
    ext j; simp
  rw [hMI0, Set.univ_inter, hWm, hFilt_m] at hfull
  have hsum_pow :
      (∑ J ∈ (Finset.univ : Finset (Fin m)).powerset, bnd (∅ ∪ J)) =
        (∑ j ∈ Finset.range (k + 1), m.choose j) * (2 * d) ^ k := by
    simp_rw [Finset.empty_union, bnd, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard_eq :
        ((Finset.univ : Finset (Fin m)).powerset.filter fun J ↦ J.card ≤ k).card =
          ∑ j ∈ Finset.range (k + 1),
            ((Finset.univ : Finset (Fin m)).powersetCard j).card := by
      have hbi :
          ((Finset.univ : Finset (Fin m)).powerset.filter fun J ↦ J.card ≤ k) =
            (Finset.range (k + 1)).biUnion
              (fun j ↦ (Finset.univ : Finset (Fin m)).powersetCard j) := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
        exact ⟨fun h ↦ ⟨J.card, h, rfl⟩, fun ⟨j, hj, hcard⟩ ↦ hcard ▸ hj⟩
      rw [hbi, Finset.card_biUnion]
      intro i _ j _ hij
      change Disjoint ((Finset.univ : Finset (Fin m)).powersetCard i)
        ((Finset.univ : Finset (Fin m)).powersetCard j)
      rw [Finset.disjoint_left]
      intro J hJi hJj
      exact hij ((Finset.mem_powersetCard.mp hJi).2.symm.trans (Finset.mem_powersetCard.mp hJj).2)
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rwa [hsum_pow] at hfull

/-- **Warren's theorem (combinatorial sum form)**:
For $p_1, \dots, p_m \in \mathbb{R}[x_1, \dots, x_k]$ ($k \ge 1, d \ge 1$) of total degree at most
$d$, the number of `> 0` / `≤ 0` sign patterns realized by $x \in \mathbb{R}^k$ is at most
$\sum_{j=0}^k \binom{m}{j} (2d)^k$. -/
theorem warren_sign_patterns_sum_choose {k m d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (p : Fin m → MvPolynomial (Fin k) ℝ) (hdeg : ∀ i, (p i).totalDegree ≤ d) :
    Set.ncard {s : Fin m → Bool |
      ∃ x : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval x (p i))} ≤
      (∑ j ∈ Finset.range (k + 1), m.choose j) * (2 * d) ^ k := by
  classical
  let Pats := Finset.univ.filter fun s : Fin m → Bool ↦
    ∃ x : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval x (p i))
  have hPats_ncard : Set.ncard {s : Fin m → Bool |
      ∃ x : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval x (p i))} = Pats.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext s
    simp only [Pats, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
  rw [hPats_ncard]
  have hrep : ∀ s : Pats, ∃ x : Fin k → ℝ, ∀ i, (s.1 i = true ↔ 0 < MvPolynomial.aeval x (p i)) :=
    fun s ↦ (Finset.mem_filter.mp s.2).2
  choose x_of hx_of using hrep
  let PosVals : Finset ℝ :=
    ((Finset.univ : Finset (Pats × Fin m)).filter (fun q ↦ q.1.1 q.2 = true)).image
      (fun q ↦ MvPolynomial.aeval (x_of q.1) (p q.2))
  have hδ₀_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (s : Pats) (i : Fin m), s.1 i = true → δ₀ ≤ MvPolynomial.aeval (x_of s) (p i) := by
    by_cases hne : PosVals.Nonempty
    · refine ⟨PosVals.min' hne, ?_, ?_⟩
      · obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp (Finset.min'_mem PosVals hne)
        rw [← hq_eq]
        exact (hx_of q.1 q.2).mp (Finset.mem_filter.mp hq).2
      · intro s i hsi
        exact Finset.min'_le PosVals _ (Finset.mem_image.mpr
          ⟨(s, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, rfl⟩)
    · refine ⟨1, zero_lt_one, fun s i hsi ↦ ?_⟩
      exfalso
      exact hne ⟨MvPolynomial.aeval (x_of s) (p i), Finset.mem_image.mpr
        ⟨(s, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, rfl⟩⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hδ₀_ex
  obtain ⟨c, hc_Ioo, hc_reg⟩ := exists_generic_shifts p hδ₀_pos
  let q : Fin m → MvPolynomial (Fin k) ℝ := fun i ↦ p i - MvPolynomial.C (c i)
  have hq_deg : ∀ i, (q i).totalDegree ≤ d := fun i ↦
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (hdeg i)
  have hq_eval : ∀ x i, MvPolynomial.aeval x (q i) = MvPolynomial.aeval x (p i) - c i := by
    intro x i; simp [q]
  have hq_reg : ∀ (I : Finset (Fin m)) (x : Fin k → ℝ),
      (∀ i ∈ I, MvPolynomial.aeval x (q i) = 0) →
      Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ fun i : I ↦ MvPolynomial.aeval y (q i.1)) x) := by
    intro I x hx
    have hfun : (fun y : Fin k → ℝ ↦ fun i : I ↦ MvPolynomial.aeval y (q i.1)) =
        fun y ↦ (fun i : I ↦ MvPolynomial.aeval y (p i.1)) - (fun i : I ↦ c i.1) := by
      ext y i; simp [hq_eval]
    rw [hfun, fderiv_sub_const]
    exact hc_reg I x fun i hi ↦ sub_eq_zero.mp (by simpa [hq_eval] using hx i hi)
  have hfull := warren_components_regular_arrangement hk hd q hq_deg hq_reg
  have hx_in_Wm : ∀ s : Pats, ∀ i : Fin m, MvPolynomial.aeval (x_of s) (q i) ≠ 0 := by
    intro s i; rw [hq_eval]
    by_cases hsi : s.1 i = true
    · linarith [hδ₀_le s i hsi, (hc_Ioo i).2]
    · linarith [not_lt.mp (mt (hx_of s i).mpr hsi), (hc_Ioo i).1]
  have hx_dist : ∀ s₁ s₂ : Pats, s₁ ≠ s₂ →
      connectedComponentIn {x : Fin k → ℝ | ∀ i : Fin m, MvPolynomial.aeval x (q i) ≠ 0}
          (x_of s₁) ≠
        connectedComponentIn {x : Fin k → ℝ | ∀ i : Fin m, MvPolynomial.aeval x (q i) ≠ 0}
          (x_of s₂) := by
    intro s₁ s₂ hne heq
    have ⟨i, hi⟩ : ∃ i : Fin m, s₁.1 i ≠ s₂.1 i := by
      by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
    let C := connectedComponentIn {x : Fin k → ℝ | ∀ j : Fin m, MvPolynomial.aeval x (q j) ≠ 0}
      (x_of s₁)
    have hx1C : x_of s₁ ∈ C := mem_connectedComponentIn (hx_in_Wm s₁)
    have hx2C : x_of s₂ ∈ C := by
      change x_of s₂ ∈ connectedComponentIn _ (x_of s₁)
      rw [heq]; exact mem_connectedComponentIn (hx_in_Wm s₂)
    have hcont : Continuous (fun x : Fin k → ℝ ↦ MvPolynomial.aeval x (q i)) :=
      (contDiff_mvPoly_real (q i)).continuous
    have hcov : C ⊆ {x | 0 < MvPolynomial.aeval x (q i)} ∪
        {x | MvPolynomial.aeval x (q i) < 0} := fun x hx ↦
      (lt_or_gt_of_ne (connectedComponentIn_subset _ _ hx i)).symm
    have hsign : ∀ s : Pats,
        (s.1 i = true → 0 < MvPolynomial.aeval (x_of s) (q i)) ∧
        (s.1 i = false → MvPolynomial.aeval (x_of s) (q i) < 0) := fun s ↦ by
      rw [hq_eval]
      refine ⟨fun ht ↦ by linarith [hδ₀_le s i ht, (hc_Ioo i).2], fun hf ↦ ?_⟩
      linarith [not_lt.mp (mt (hx_of s i).mpr (by simp [hf])), (hc_Ioo i).1]
    have hboth : (C ∩ {x | 0 < MvPolynomial.aeval x (q i)}).Nonempty ∧
        (C ∩ {x | MvPolynomial.aeval x (q i) < 0}).Nonempty := by
      cases hs1 : s₁.1 i <;> cases hs2 : s₂.1 i
      · exact (hi (hs1.trans hs2.symm)).elim
      · exact ⟨⟨x_of s₂, hx2C, (hsign s₂).1 hs2⟩, ⟨x_of s₁, hx1C, (hsign s₁).2 hs1⟩⟩
      · exact ⟨⟨x_of s₁, hx1C, (hsign s₁).1 hs1⟩, ⟨x_of s₂, hx2C, (hsign s₂).2 hs2⟩⟩
      · exact (hi (hs1.trans hs2.symm)).elim
    obtain ⟨z, _, hzpos, hzneg⟩ := isPreconnected_connectedComponentIn _ _
      (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const) hcov hboth.1 hboth.2
    exact (lt_asymm hzpos hzneg).elim
  let eP : Fin Pats.card ≃ Pats := (Fintype.equivFinOfCardEq (by simp)).symm
  exact hfull Pats.card (fun a ↦ x_of (eP a)) (fun a ↦ hx_in_Wm (eP a))
    (fun a b hab ↦ hx_dist (eP a) (eP b) (fun h ↦ hab (eP.injective h)))

private lemma sum_choose_le_exp_div_pow {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) ≤
      (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (k : ℝ) / (m : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hm_pos
  have hx_le1 : x ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hkm)
  have h1 : x ^ k * ((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) ≤ (1 + x) ^ m := by
    rw [Nat.cast_sum, Finset.mul_sum]
    calc ∑ j ∈ Finset.range (k + 1), x ^ k * (m.choose j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), x ^ j * (m.choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx_pos.le hx_le1 hjk)
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), x ^ j * (m.choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hkm))
            (fun j _ _ ↦ by positivity)
      _ = (1 + x) ^ m := by
          rw [add_comm 1 x, add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ by simp
  have h2 : (1 + x) ^ m ≤ Real.exp 1 ^ k := by
    have hstep : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by positivity) hstep m
      _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (k : ℝ) := by
          congr 1; dsimp only [x]; field_simp [hm_pos.ne']
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hxk_pos : 0 < x ^ k := pow_pos hx_pos k
  have h3 : ((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) ≤ Real.exp 1 ^ k / x ^ k :=
    (le_div_iff₀' hxk_pos).mpr (h1.trans h2)
  have h4 : Real.exp 1 ^ k / x ^ k = (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
    rw [← div_pow]
    congr 1
    dsimp only [x]
    field_simp [hk_pos.ne', hm_pos.ne']
  rwa [h4] at h3

/-- **Warren's theorem (asymptotic exponential form)**:
For $m \ge k \ge 1$ and $d \ge 1$, the number of `> 0` / `≤ 0` sign patterns realized by $m$
real polynomials of degree at most $d$ in $k$ variables is at most $(2 e d m / k)^k$. -/
theorem warren_sign_patterns_le {k m d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hkm : k ≤ m)
    (p : Fin m → MvPolynomial (Fin k) ℝ) (hdeg : ∀ i, (p i).totalDegree ≤ d) :
    (Set.ncard {s : Fin m → Bool |
      ∃ x : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval x (p i))} : ℝ) ≤
      (2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (k : ℝ)) ^ k := by
  have h1 := warren_sign_patterns_sum_choose hk hd p hdeg
  have h1R : (Set.ncard {s : Fin m → Bool |
      ∃ x : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval x (p i))} : ℝ) ≤
      ((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) * ((2 * d : ℕ) : ℝ) ^ k := by
    exact_mod_cast h1
  refine h1R.trans ?_
  calc ((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) * ((2 * d : ℕ) : ℝ) ^ k
      ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k * ((2 * d : ℕ) : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (sum_choose_le_exp_div_pow hk hkm) (by positivity)
    _ = (2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]
        congr 1
        push_cast
        ring

/-- Algebraic consequence of Warren's bound: if $2^m \le (2 e d m / k)^k$ with $k, d \ge 1$ and
$m \ge k$, then $m \le 2 k \ln(12 d)$. -/
private lemma nat_le_two_mul_log_twelve_of_warren {k m d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hkm : k ≤ m) (hpow : (2 : ℝ) ^ m ≤ (2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (k : ℝ)) ^ k) :
    (m : ℝ) ≤ 2 * (k : ℝ) * Real.log (12 * (d : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (m : ℝ) / (k : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hk_pos
  have hlog_le : (m : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) * x) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    have harg : 2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (k : ℝ) = 2 * Real.exp 1 * (d : ℝ) * x := by
      dsimp only [x]; ring
    rwa [harg] at h1
  have hdiv : x * Real.log 2 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) * x) := by
    have hmul : (k : ℝ) * (x * Real.log 2) ≤ (k : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) * x) := by
      have : (k : ℝ) * (x * Real.log 2) = (m : ℝ) * Real.log 2 := by
        dsimp only [x]; field_simp [hk_pos.ne']
      rwa [this]
    exact le_of_mul_le_mul_left hmul hk_pos
  have htan : Real.log x ≤ x / 6 + Real.log 6 - 1 := by
    have h1 : Real.log (x / 6) ≤ x / 6 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
    linarith
  have hlog_expand : Real.log (2 * Real.exp 1 * (d : ℝ) * x) =
      Real.log 2 + 1 + Real.log (d : ℝ) + Real.log x := by
    rw [Real.log_mul (by positivity) hx_pos.ne',
      Real.log_mul (by positivity) hd_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  have hlog12 : Real.log 2 + Real.log 6 + Real.log (d : ℝ) = Real.log (12 * (d : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) hd_pos.ne']
    norm_num
  have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hx_le : x ≤ 2 * Real.log (12 * (d : ℝ)) := by
    have hstep : x * (Real.log 2 - 1 / 6) ≤ Real.log (12 * (d : ℝ)) := by
      linarith
    have hhalf : x / 2 ≤ x * (Real.log 2 - 1 / 6) := by nlinarith
    linarith
  have hm_eq : (m : ℝ) = (k : ℝ) * x := by
    dsimp only [x]; field_simp [hk_pos.ne']
  rw [hm_eq]
  nlinarith

/-- If a polynomial family of `k` real parameters and total degree at most `d` shatters `m`
input-threshold pairs `(x_i, t_i)`, then `m ≤ 2 k ln(12 d)`. -/
theorem card_shattered_polyFamily_le {X : Type*} {k d : ℕ}
    {ℱ : Set (X → ℝ)}
    (hpoly : ∃ P : X → MvPolynomial (Fin k) ℝ,
      (∀ x, (P x).totalDegree ≤ d) ∧
      ∀ h ∈ ℱ, ∃ w : Fin k → ℝ, ∀ x, h x = MvPolynomial.aeval w (P x))
    {S : Finset (X × ℝ)}
    (hshat : Cslib.MachineLearning.PACLearning.SetShatters (thresholdConceptClass ℱ) ↑S) :
    (S.card : ℝ) ≤ 2 * (k : ℝ) * Real.log (12 * (d : ℝ)) := by
  classical
  obtain ⟨P, hP_deg, hP_rep⟩ := hpoly
  -- Degenerate cases `k = 0` or `d = 0`: every `h ∈ ℱ` is identical, so `S.card = 0`
  by_cases hkd : k = 0 ∨ d = 0
  · have hS0 : S.card = 0 := by
      by_contra hne
      have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨p₀, hp₀⟩ := hSne
      obtain ⟨c₁, hc₁_mem, h1⟩ :=
        hshat {p₀} (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hp₀))
      obtain ⟨h₁, hh₁, hc₁⟩ := mem_thresholdConceptClass.mp hc₁_mem
      obtain ⟨c₂, hc₂_mem, h2⟩ := hshat ∅ (Set.empty_subset _)
      obtain ⟨h₂, hh₂, hc₂⟩ := mem_thresholdConceptClass.mp hc₂_mem
      obtain ⟨w₁, hw₁⟩ := hP_rep h₁ hh₁
      obtain ⟨w₂, hw₂⟩ := hP_rep h₂ hh₂
      have heq_h : h₁ p₀.1 = h₂ p₀.1 := by
        rw [hw₁, hw₂]
        rcases hkd with rfl | rfl
        · have hw : w₁ = w₂ := funext fun i ↦ i.elim0
          rw [hw]
        · have hdeg0 : (P p₀.1).totalDegree = 0 := Nat.eq_zero_of_le_zero (hP_deg p₀.1)
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, MvPolynomial.aeval_C,
            MvPolynomial.aeval_C]
      have hc1t : c₁ p₀ = true := (h1.symm ▸ Set.mem_singleton p₀).1
      have hlt1 : p₀.2 < h₁ p₀.1 := (hc₁ p₀).mp hc1t
      have hc2t : c₂ p₀ = true := (hc₂ p₀).mpr (heq_h ▸ hlt1)
      have hmem2 : p₀ ∈ (∅ : Set (X × ℝ)) := h2 ▸ ⟨hc2t, Finset.mem_coe.mpr hp₀⟩
      exact hmem2
    rw [hS0, Nat.cast_zero]
    rcases hkd with rfl | rfl
    · simp
    · simp
  push Not at hkd
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hkd.1
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hkd.2
  let m := S.card
  by_cases hkm : m < k
  · have hlog12 : (1 : ℝ) ≤ 2 * Real.log (12 * (d : ℝ)) := by
      have hd1 : (12 : ℝ) ≤ 12 * (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have h12_gt : Real.exp 1 < 12 * (d : ℝ) := by
        have := Real.exp_one_lt_d9; linarith
      have hlog_gt : 1 < Real.log (12 * (d : ℝ)) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h12_gt
      linarith
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm.le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  push Not at hkm
  let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let q : Fin m → MvPolynomial (Fin k) ℝ := fun i ↦ P (eS i).1.1 - MvPolynomial.C (eS i).1.2
  have hq_deg : ∀ i, (q i).totalDegree ≤ d := fun i ↦
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (hP_deg (eS i).1.1)
  -- Every pattern `s : Fin m → Bool` is realized by some `w : Fin k → ℝ`
  have hall_pat : ∀ s : Fin m → Bool,
      ∃ w : Fin k → ℝ, ∀ i : Fin m, (s i = true ↔ 0 < MvPolynomial.aeval w (q i)) := by
    intro s
    let T : Set (X × ℝ) := (fun i : Fin m ↦ (eS i).1) '' {i : Fin m | s i = true}
    have hT_sub : T ⊆ (S : Set (X × ℝ)) := by
      rintro _ ⟨i, _, rfl⟩
      exact Finset.mem_coe.mpr (eS i).2
    obtain ⟨c, hc_mem, hT_eq⟩ := hshat T hT_sub
    obtain ⟨h, hh, hc⟩ := mem_thresholdConceptClass.mp hc_mem
    obtain ⟨w, hw⟩ := hP_rep h hh
    refine ⟨w, fun i ↦ ?_⟩
    have hiff : (eS i).1 ∈ T ↔ s i = true := by
      constructor
      · rintro ⟨j, hj, hjeq⟩
        have : j = i := eS.injective (Subtype.ext hjeq)
        exact this ▸ hj
      · intro hsi
        exact ⟨i, hsi, rfl⟩
    have hmem : (eS i).1 ∈ T ↔ (eS i).1.2 < h (eS i).1.1 := by
      rw [← hT_eq, ← hc (eS i).1]
      exact ⟨fun hp ↦ hp.1, fun hci ↦ ⟨hci, Finset.mem_coe.mpr (eS i).2⟩⟩
    rw [← hiff, hmem, hw]
    simp [q, sub_pos]
  have hcard_eq : Set.ncard {s : Fin m → Bool |
      ∃ w : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval w (q i))} = 2 ^ m := by
    have hset : {s : Fin m → Bool |
        ∃ w : Fin k → ℝ, ∀ i, (s i = true ↔ 0 < MvPolynomial.aeval w (q i))} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hall_pat
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hwarren := warren_sign_patterns_le hk hd hkm q hq_deg
  rw [hcard_eq] at hwarren
  have hpow : (2 : ℝ) ^ m ≤ (2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (k : ℝ)) ^ k := by
    simpa [Nat.cast_pow] using hwarren
  exact nat_le_two_mul_log_twelve_of_warren hk hd hkm hpow

/-- **Finiteness of pseudo-dimension for polynomial families**: any class parameterized by `k` real
weights via polynomials of total degree at most `d` has finite pseudo-dimension. -/
theorem hasFinitePseudoDim_of_polyFamily {X : Type*} {k d : ℕ} {ℱ : Set (X → ℝ)}
    (hpoly : ∃ P : X → MvPolynomial (Fin k) ℝ,
      (∀ x, (P x).totalDegree ≤ d) ∧
      ∀ h ∈ ℱ, ∃ w : Fin k → ℝ, ∀ x, h x = MvPolynomial.aeval w (P x)) :
    HasFinitePseudoDim ℱ := by
  let B : ℕ := Nat.floor (2 * (k : ℝ) * Real.log (12 * (d : ℝ)))
  have hle : epseudoDim ℱ ≤ (B : ℕ∞) := by
    rw [epseudoDim_eq_evcDim, Cslib.MachineLearning.PACLearning.evcDim_le_iff]
    intro S hshat
    exact Nat.cast_le.mpr (Nat.le_floor (card_shattered_polyFamily_le hpoly hshat))
  exact hasFinitePseudoDim_of_epseudoDim_le hle

/-- **Pseudo-dimension bound for polynomial families (Khavari & Rabusseau 2021 / Warren 1968)**:
For any hypothesis class $\mathcal{F}$ parameterized by $k$ real weights via polynomials of degree
at most $d$, $\mathrm{Pdim}(\mathcal{F}) \le 2 k \ln(12 d)$. -/
theorem pseudoDim_of_polyFamily_le {X : Type*} {k d : ℕ} {ℱ : Set (X → ℝ)}
    (hpoly : ∃ P : X → MvPolynomial (Fin k) ℝ,
      (∀ x, (P x).totalDegree ≤ d) ∧
      ∀ h ∈ ℱ, ∃ w : Fin k → ℝ, ∀ x, h x = MvPolynomial.aeval w (P x)) :
    (pseudoDim ℱ : ℝ) ≤ 2 * (k : ℝ) * Real.log (12 * (d : ℝ)) := by
  let B : ℕ := Nat.floor (2 * (k : ℝ) * Real.log (12 * (d : ℝ)))
  have hle : epseudoDim ℱ ≤ (B : ℕ∞) := by
    rw [epseudoDim_eq_evcDim, Cslib.MachineLearning.PACLearning.evcDim_le_iff]
    intro S hshat
    exact Nat.cast_le.mpr (Nat.le_floor (card_shattered_polyFamily_le hpoly hshat))
  have hnat : pseudoDim ℱ ≤ B := pseudoDim_le_of_epseudoDim_le hle
  have hnn : 0 ≤ 2 * (k : ℝ) * Real.log (12 * (d : ℝ)) := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd1 : (1 : ℝ) ≤ 12 * (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg hd1)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnn)

end Papers.arxiv_2604_25631
