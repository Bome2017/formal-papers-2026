module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Tommaso Cremaschi, "The
   Asayama-Matsumoto conjecture and a refined discrepancy bound", arXiv:2608.21585,
   https://arxiv.org/abs/2608.21585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21585.RefinedBound

import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Open Residue Class $n \equiv 5 \pmod 6$ and Threshold Sharpness

Formalizes the open question for the remaining residue class $n \equiv 5 \pmod 6$ ($n \ge 11$),
the equivalence between the residue-unrestricted refined bound for $n \ge 6$ and that open
conjecture, and threshold sharpness at $n = 4$ and $n = 5$:

1. **Open question at order $n$ and for $n \equiv 5 \pmod 6$**:
   `RefinedDiscrepancyModSixFiveAt` and `RefinedDiscrepancyModSixFiveConjecture` with
   `_def`/`_iff` characterizations, universe-polymorphic `Fintype` equivalence
   (`refinedDiscrepancyModSixFiveAt_iff_fintype`), and unconditional validity outside
   $n \equiv 5 \pmod 6$ (`refinedDiscrepancyModSixFiveAt_of_six_le`).
2. **Equivalence to the unrestricted refined bound**:
   `forall_surfaceDiscrepancy_le_refinedBound_iff` and
   `forall_rotationDiscrepancy_le_refinedBound_iff`.
3. **Threshold sharpness at $n = 4$ and $n = 5$**:
   `refinedBound_four_eq_zero`, `two_mul_natCeil_add_two_div_three_gt_five`,
   `two_mul_natCeil_add_two_div_three_le_iff`, and `not_refinedDiscrepancyModSixFiveAt_five`.

## Main declarations

* `Papers.arxiv_2608_21585.RefinedDiscrepancyModSixFiveAt`,
  `Papers.arxiv_2608_21585.RefinedDiscrepancyModSixFiveConjecture`,
  `Papers.arxiv_2608_21585.refinedDiscrepancyModSixFiveAt_iff_fintype`,
  `Papers.arxiv_2608_21585.refinedDiscrepancyModSixFiveAt_of_six_le`,
  `Papers.arxiv_2608_21585.forall_surfaceDiscrepancy_le_refinedBound_iff`,
  `Papers.arxiv_2608_21585.forall_rotationDiscrepancy_le_refinedBound_iff`.
* `Papers.arxiv_2608_21585.refinedBound_four_eq_zero`,
  `Papers.arxiv_2608_21585.two_mul_natCeil_add_two_div_three_gt_five`,
  `Papers.arxiv_2608_21585.two_mul_natCeil_add_two_div_three_le_iff`,
  `Papers.arxiv_2608_21585.not_refinedDiscrepancyModSixFiveAt_five`.

## Source correspondence

Corresponds to `asayama_matsumoto_conj.tex` (`arXiv:2608.21585`),
Section 1 (`\label{eq:refined-intro}`, lines 92--93) and Section 3 (`\label{tab:census}`, lines
355--359).

## Formalization Notes

None.
-/

public section

universe u w

open scoped Finset

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Open Question for $n \equiv 5 \pmod 6$ -/

section OpenConjecture

private lemma card_filter_true_add_false_conj {V : Type*} [Fintype V] (c : V → Bool) :
    #{v : V | c v = true} + #{v : V | c v = false} = Fintype.card V := by
  have hpart : #{v : V | c v = true} + #{v : V | ¬ c v = true} = Fintype.card V :=
    Finset.card_filter_add_card_filter_not (fun v ↦ c v = true)
  have hneg : #{v : V | ¬ c v = true} = #{v : V | c v = false} :=
    congrArg Finset.card (by ext v; simp)
  rwa [hneg] at hpart

private lemma connected_of_surfaceEmbedding {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) : G.Connected := by
  obtain ⟨⟨v₀⟩, hpre⟩ := G.toSerreGraph.connected_iff.mp Φ.connected
  refine (connected_iff G).mpr ⟨fun u v ↦ ?_, ⟨v₀⟩⟩
  obtain ⟨p⟩ := G.toSerreGraph.preconnected_iff.mp hpre u v
  induction p with
  | nil => exact Reachable.refl u
  | @cons x y _ d ih =>
    obtain ⟨d₀, hsrc, htgt⟩ := d
    have h1 : (d₀ : G.Dart).fst = x := hsrc
    have h2 : (d₀ : G.Dart).snd = y := htgt
    exact ih.trans (Adj.reachable (by rw [← h1, ← h2]; exact (d₀ : G.Dart).adj))

private lemma reindexFace_isPolychromatic_iff {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) {F' : Type*} (e : F' ≃ Φ.Face) (c : V → Bool) :
    IsSurfacePolychromatic (Φ.reindexFace e) c ↔ IsSurfacePolychromatic Φ c := by
  rw [isSurfacePolychromatic_iff, isSurfacePolychromatic_iff]
  have hverts : ∀ f' : F', (Φ.reindexFace e).faceVertices f' = Φ.faceVertices (e f') := fun f' ↦ by
    ext v
    refine ((Φ.reindexFace e).mem_faceVertices_iff (f := f')).trans
      ((exists_congr fun i ↦ ?_).trans (Φ.mem_faceVertices_iff (f := e f')).symm)
    exact Iff.of_eq
      (congrArg (· = v) (congrArg (fun d : G.Dart ↦ d.fst) (Φ.reindexFace_side e f' i)))
  constructor
  · intro h f
    have hf := h (e.symm f)
    rwa [hverts (e.symm f), e.apply_symm_apply] at hf
  · intro h f'
    have hf := h (e f')
    rw [← hverts f'] at hf
    exact hf

private lemma reindexFace_surfaceDiscrepancy {V : Type u} [Fintype V] {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) {F' : Type*} (e : F' ≃ Φ.Face) :
    surfaceDiscrepancy (Φ.reindexFace e) = surfaceDiscrepancy Φ := by
  rw [surfaceDiscrepancy_def, surfaceDiscrepancy_def]
  congr 1
  ext k
  rw [mem_surfaceDiscrepancySet_iff, mem_surfaceDiscrepancySet_iff]
  exact exists_congr fun c ↦ and_congr_left fun _ ↦ reindexFace_isPolychromatic_iff Φ e c

/-- The open refined discrepancy property at order `n`: every genus-`0` closed 2-cell surface
triangulation on `Fin n` has polychromatic discrepancy at most `refinedBound n`. -/
def RefinedDiscrepancyModSixFiveAt (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) (Φ : G.SurfaceEmbedding.{0, 0}),
    Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) →
      surfaceDiscrepancy Φ ≤ refinedBound n

/-- Definitional expansion of `RefinedDiscrepancyModSixFiveAt`. -/
theorem refinedDiscrepancyModSixFiveAt_def (n : ℕ) :
    RefinedDiscrepancyModSixFiveAt n =
      ∀ (G : SimpleGraph (Fin n)) (Φ : G.SurfaceEmbedding.{0, 0}),
        Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) →
          surfaceDiscrepancy Φ ≤ refinedBound n := by rfl

/-- Characterization of `RefinedDiscrepancyModSixFiveAt`. -/
@[simp, grind =]
theorem refinedDiscrepancyModSixFiveAt_iff {n : ℕ} :
    RefinedDiscrepancyModSixFiveAt n ↔
      ∀ (G : SimpleGraph (Fin n)) (Φ : G.SurfaceEmbedding.{0, 0}),
        Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) →
          surfaceDiscrepancy Φ ≤ refinedBound n := Iff.rfl

/-- Universe-polymorphic equivalence between `RefinedDiscrepancyModSixFiveAt n` and
the same bound quantified over all finite vertex types `V : Type u` with `Fintype.card V = n` and
face types in `Type w`. -/
theorem refinedDiscrepancyModSixFiveAt_iff_fintype {n : ℕ} :
    RefinedDiscrepancyModSixFiveAt n ↔
      ∀ (V : Type u) [Fintype V], Fintype.card V = n →
        ∀ (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{u, w}),
          Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) →
            surfaceDiscrepancy Φ ≤ refinedBound n := by
  constructor
  · intro h V _ hcard G Φ hg htri
    let e₀ : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let H : SimpleGraph (Fin n) := G.comap e₀.symm
    let e : G ≃g H :=
      { toEquiv := e₀
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    let P : G.PlanarRotation := Φ.toPlanarRotation hg
    have hP : P.IsTriangularRotation := Φ.isTriangularRotation_toPlanarRotation hg htri
    let P' : H.PlanarRotation := P.ofIso e
    have hP' : P'.IsTriangularRotation := hP.ofIso e
    have hconnG : G.Connected := connected_of_surfaceEmbedding Φ
    have hconnH : H.Connected := e.connected_iff.mp hconnG
    have hneG : Nonempty G.Dart := inferInstanceAs (Nonempty Φ.toSurfaceModel.graph.E)
    have hneH : Nonempty H.Dart := hneG.map (isoDartEquiv e)
    let Ψ : H.SurfaceEmbedding.{0, 0} := P'.toSurfaceEmbedding hconnH hneH
    have hΨg : Ψ.genus = 0 := P'.genus_toSurfaceEmbedding hconnH hneH
    have hΨtri : ∀ f : Ψ.Face, Ψ.sides f = 3 :=
      P'.sides_toSurfaceEmbedding_eq_three hP' hconnH hneH
    have hdisc : surfaceDiscrepancy Φ = surfaceDiscrepancy Ψ := by
      rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri,
        ← rotationDiscrepancy_ofIso P e,
        ← rotationDiscrepancy_toSurfaceEmbedding P' hP' hconnH hneH]
    rw [hdisc]
    exact h H Ψ hΨg hΨtri
  · intro h G Φ hg htri
    let V := ULift.{u} (Fin n)
    let e₀ : Fin n ≃ V := Equiv.ulift.symm
    let H : SimpleGraph V := G.comap Equiv.ulift
    let e : G ≃g H :=
      { toEquiv := e₀
        map_rel_iff' := fun {a b} ↦ Iff.rfl }
    let P : G.PlanarRotation := Φ.toPlanarRotation hg
    have hP : P.IsTriangularRotation := Φ.isTriangularRotation_toPlanarRotation hg htri
    let P' : H.PlanarRotation := P.ofIso e
    have hP' : P'.IsTriangularRotation := hP.ofIso e
    have hconnG : G.Connected := connected_of_surfaceEmbedding Φ
    have hconnH : H.Connected := e.connected_iff.mp hconnG
    have hneG : Nonempty G.Dart := inferInstanceAs (Nonempty Φ.toSurfaceModel.graph.E)
    have hneH : Nonempty H.Dart := hneG.map (isoDartEquiv e)
    let Ψ₀ : H.SurfaceEmbedding.{u, u} := P'.toSurfaceEmbedding hconnH hneH
    have _ : Fintype Ψ₀.Face := Fintype.ofFinite Ψ₀.Face
    let eF : ULift.{w} (Fin (Fintype.card Ψ₀.Face)) ≃ Ψ₀.Face :=
      Equiv.ulift.trans (Fintype.equivFin Ψ₀.Face).symm
    let Ψ : H.SurfaceEmbedding.{u, w} := Ψ₀.reindexFace eF
    have hΨg : Ψ.genus = 0 := by
      rw [Ψ₀.reindexFace_genus eF]
      exact P'.genus_toSurfaceEmbedding hconnH hneH
    have hΨtri : ∀ f : Ψ.Face, Ψ.sides f = 3 := fun f ↦ by
      rw [Ψ₀.reindexFace_sides eF f]
      exact P'.sides_toSurfaceEmbedding_eq_three hP' hconnH hneH (eF f)
    have hdisc : surfaceDiscrepancy Φ = surfaceDiscrepancy Ψ := by
      rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri,
        ← rotationDiscrepancy_ofIso P e,
        ← rotationDiscrepancy_toSurfaceEmbedding P' hP' hconnH hneH,
        reindexFace_surfaceDiscrepancy Ψ₀ eF]
    have hcard : Fintype.card V = n := by simp [V]
    rw [hdisc]
    exact h V hcard H Ψ hΨg hΨtri

/-- Open conjecture for the remaining residue class `n ≡ 5 (mod 6)` (`n ≥ 11`): every
`n`-vertex genus-`0` plane triangulation with `n = 6 * k + 5` (`1 ≤ k`) satisfies
`surfaceDiscrepancy Φ ≤ refinedBound n`. -/
def RefinedDiscrepancyModSixFiveConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → RefinedDiscrepancyModSixFiveAt (6 * k + 5)

/-- Definitional expansion of `RefinedDiscrepancyModSixFiveConjecture`. -/
theorem refinedDiscrepancyModSixFiveConjecture_def :
    RefinedDiscrepancyModSixFiveConjecture =
      ∀ k : ℕ, 1 ≤ k → RefinedDiscrepancyModSixFiveAt (6 * k + 5) := by rfl

/-- Characterization of `RefinedDiscrepancyModSixFiveConjecture`. -/
@[simp, grind =]
theorem refinedDiscrepancyModSixFiveConjecture_iff :
    RefinedDiscrepancyModSixFiveConjecture ↔
      ∀ k : ℕ, 1 ≤ k → RefinedDiscrepancyModSixFiveAt (6 * k + 5) := Iff.rfl

/-- Every order `n ≥ 6` with `n % 6 ≠ 5` unconditionally satisfies
`RefinedDiscrepancyModSixFiveAt n`. -/
theorem refinedDiscrepancyModSixFiveAt_of_six_le {n : ℕ} (hn : 6 ≤ n) (hmod : n % 6 ≠ 5) :
    RefinedDiscrepancyModSixFiveAt n := by
  rw [refinedDiscrepancyModSixFiveAt_iff]
  intro G Φ hg htri
  have hn' : 6 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hmod' : Fintype.card (Fin n) % 6 ≠ 5 := by rw [Fintype.card_fin]; exact hmod
  simpa [Fintype.card_fin] using surfaceDiscrepancy_le_refinedBound Φ hg htri hn' hmod'

/-- Validity of the refined discrepancy bound across all genus-`0` triangulated closed 2-cell
surface embeddings on `n ≥ 6` vertices (without residue restriction) is equivalent to
`RefinedDiscrepancyModSixFiveConjecture`. -/
theorem forall_surfaceDiscrepancy_le_refinedBound_iff :
    (∀ (V : Type u) [Fintype V], 6 ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{u, w}),
        Φ.genus = 0 → (∀ f : Φ.Face, Φ.sides f = 3) →
          surfaceDiscrepancy Φ ≤ refinedBound (Fintype.card V)) ↔
      RefinedDiscrepancyModSixFiveConjecture := by
  rw [refinedDiscrepancyModSixFiveConjecture_iff]
  constructor
  · intro h k hk
    refine refinedDiscrepancyModSixFiveAt_iff_fintype.{u, w}.mpr
      fun V _ hcard G Φ hg htri ↦ ?_
    have h6 : 6 ≤ Fintype.card V := by omega
    simpa only [hcard] using h V h6 G Φ hg htri
  · intro hconj V _ hn G Φ hg htri
    by_cases hmod : Fintype.card V % 6 = 5
    · set k := Fintype.card V / 6
      have hk : 1 ≤ k := by omega
      have hcard : Fintype.card V = 6 * k + 5 := by omega
      have hat : RefinedDiscrepancyModSixFiveAt (6 * k + 5) := hconj k hk
      simpa only [← hcard] using
        (refinedDiscrepancyModSixFiveAt_iff_fintype.{u, w}.mp hat) V hcard G Φ hg htri
    · exact surfaceDiscrepancy_le_refinedBound Φ hg htri hn hmod

/-- Validity of the refined discrepancy bound across all connected triangular planar rotation
systems on `n ≥ 6` vertices (without residue restriction) is equivalent to
`RefinedDiscrepancyModSixFiveConjecture`. -/
theorem forall_rotationDiscrepancy_le_refinedBound_iff :
    (∀ (V : Type u) [Fintype V], 6 ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) (P : G.PlanarRotation),
        G.Connected → P.IsTriangularRotation →
          rotationDiscrepancy P ≤ refinedBound (Fintype.card V)) ↔
      RefinedDiscrepancyModSixFiveConjecture := by
  rw [← forall_surfaceDiscrepancy_le_refinedBound_iff.{u, u}]
  constructor
  · intro h V _ hn G Φ hg htri
    rw [← surfaceDiscrepancy_toPlanarRotation Φ hg htri]
    exact h V hn G (Φ.toPlanarRotation hg) (connected_of_surfaceEmbedding Φ)
      (Φ.isTriangularRotation_toPlanarRotation hg htri)
  · intro h V _ hn G P hconn hP
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u⟩ := hconn.nonempty
    obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial u
    let hne : Nonempty G.Dart := ⟨⟨(u, v), hadj⟩⟩
    rw [← rotationDiscrepancy_toSurfaceEmbedding P hP hconn hne]
    exact h V hn G (P.toSurfaceEmbedding hconn hne)
      (P.genus_toSurfaceEmbedding hconn hne)
      (P.sides_toSurfaceEmbedding_eq_three hP hconn hne)

end OpenConjecture

/-! ### 2. Threshold Sharpness at $n = 4$ and $n = 5$ -/

section ThresholdSharpness

/-- Threshold evaluation at `n = 4`: `2 * ⌈((4 : ℝ) + 2) / 3⌉₊ = 4` and `refinedBound 4 = 0`. -/
theorem refinedBound_four_eq_zero :
    2 * ⌈((4 : ℝ) + 2) / 3⌉₊ = 4 ∧ refinedBound 4 = 0 := by
  have hceil : ⌈((4 : ℝ) + 2) / 3⌉₊ = 2 := by simpa using natCeil_add_two_div_three_eq 4
  rw [hceil, refinedBound_eq]
  decide

/-- Threshold failure at `n = 5`: `2 * ⌈((5 : ℝ) + 2) / 3⌉₊ = 6 > 5`, so `refinedBound 5 = 0`
by natural-number truncation. -/
theorem two_mul_natCeil_add_two_div_three_gt_five :
    5 < 2 * ⌈((5 : ℝ) + 2) / 3⌉₊ ∧ refinedBound 5 = 0 := by
  have hceil : ⌈((5 : ℝ) + 2) / 3⌉₊ = 3 := by simpa using natCeil_add_two_div_three_eq 5
  rw [hceil, refinedBound_eq]
  decide

/-- Exact characterization of the orders `n : ℕ` where `2 * ⌈((n : ℝ) + 2) / 3⌉₊ ≤ n`, showing
that `6 ≤ n` is the onset of the uniform ceiling bound (with `n = 4` as the sole smaller value). -/
theorem two_mul_natCeil_add_two_div_three_le_iff (n : ℕ) :
    2 * ⌈((n : ℝ) + 2) / 3⌉₊ ≤ n ↔ n = 4 ∨ 6 ≤ n := by
  rw [natCeil_add_two_div_three_eq]
  omega

/-- Sharpness of `6 ≤ n` (and of `1 ≤ k` in `RefinedDiscrepancyModSixFiveConjecture`): at `n = 5`
(`n % 6 = 5`), a genus-`0` triangulation has odd vertex count `5`, so every polychromatic coloring
has discrepancy at least `1 > 0 = refinedBound 5`. -/
theorem not_refinedDiscrepancyModSixFiveAt_five :
    ¬ RefinedDiscrepancyModSixFiveAt 5 := by
  classical
  intro h5
  obtain ⟨G, P, hconn, hP, _, hedge, _⟩ := exists_triangulation_planarRotation (by decide : 3 ≤ 5)
  have hnt : Nontrivial (Fin 5) := inferInstance
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨v₀, hadj₀⟩ := hconn.preconnected.exists_adj_of_nontrivial u₀
  let hne : Nonempty G.Dart := ⟨⟨(u₀, v₀), hadj₀⟩⟩
  let Φ : G.SurfaceEmbedding.{0, 0} := P.toSurfaceEmbedding hconn hne
  have hg : Φ.genus = 0 := P.genus_toSurfaceEmbedding hconn hne
  have htri : ∀ f : Φ.Face, Φ.sides f = 3 := P.sides_toSurfaceEmbedding_eq_three hP hconn hne
  have hle : surfaceDiscrepancy Φ ≤ refinedBound 5 := h5 G Φ hg htri
  have hnonadj : ∃ u v : Fin 5, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    have htop : G = ⊤ := by
      ext a b
      exact ⟨fun h ↦ h.ne, fun h ↦ hall a b h⟩
    have hedge10 : G.edgeSet.ncard = 10 := by
      rw [htop, ← (⊤ : SimpleGraph (Fin 5)).coe_edgeFinset, Set.ncard_coe_finset]
      decide
    omega
  obtain ⟨u, v, huv, hnuv⟩ := hnonadj
  have hcardS : Fintype.card ({w : Fin 5 // w ≠ v}) = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  let e : {w : Fin 5 // w ≠ v} ≃ Fin 4 := Fintype.equivFinOfCardEq hcardS
  let χfn : Fin 5 → Fin 4 := fun x ↦ if hx : x = v then e ⟨u, huv⟩ else e ⟨x, hx⟩
  have hχ_valid : ∀ {a b : Fin 5}, G.Adj a b → χfn a ≠ χfn b := by
    intro a b hab
    by_cases ha : a = v
    · subst ha
      have hbv : b ≠ a := hab.ne.symm
      have hbu : u ≠ b := fun h ↦ hnuv (h ▸ hab.symm)
      simp only [χfn, hbv, ↓reduceDIte]
      exact e.injective.ne (fun h ↦ hbu (congrArg Subtype.val h))
    · by_cases hb : b = v
      · subst hb
        have hau : u ≠ a := fun h ↦ hnuv (h ▸ hab)
        simp only [χfn, ha, ↓reduceDIte]
        exact e.injective.ne (fun h ↦ hau (congrArg Subtype.val h).symm)
      · simp only [χfn, ha, hb, ↓reduceDIte]
        exact e.injective.ne (fun h ↦ hab.ne (congrArg Subtype.val h))
  let χ : G.Coloring (Fin 4) := Coloring.mk χfn hχ_valid
  have hpoly : IsTrianglePolychromatic G (twoPlusTwoMerge χ) :=
    isTrianglePolychromatic_twoPlusTwoMerge χ
  have hΦ_poly : IsSurfacePolychromatic Φ (twoPlusTwoMerge χ) := hpoly.surface htri
  have hne_set : (surfaceDiscrepancySet Φ).Nonempty :=
    surfaceDiscrepancySet_nonempty_iff.mpr ⟨_, hΦ_poly⟩
  obtain ⟨c, _, hdisc⟩ := exists_isSurfacePolychromatic_eq_discrepancy hne_set
  have hsum : #{w : Fin 5 | c w = true} + #{w : Fin 5 | c w = false} = 5 := by
    simpa using card_filter_true_add_false_conj c
  have hdisc_pos : 1 ≤ surfaceDiscrepancy Φ := by
    rw [← hdisc, coloringDiscrepancy_def]
    omega
  have hrb5 : refinedBound 5 = 0 := two_mul_natCeil_add_two_div_three_gt_five.2
  omega

end ThresholdSharpness

end Papers.arxiv_2608_21585
