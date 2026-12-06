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

public import Papers.arxiv_2608_21585.SmallOrders
public import Papers.arxiv_2608_21585.StellarGadgets

import PaperLib.Combinatorics.SurfaceEmbedding.Iso

/-!
# Extremal Bound-Attaining Plane Triangulation Families

Constructs explicit connected, $3$-vertex-connected, orientable, strong, genus-$0$ closed 2-cell
sphere triangulations attaining the exact refined and universal polychromatic discrepancy bounds at
finite census orders $n \in \{10, 12\}$ and along infinite families $n = 6k + 4$ and $n = 6k$:

1. **Concrete base triangulations and iterated $3$-vertex gadget**:
   `k4_four_faces`, `exists_base_seven`, `exists_base_nine`, `exists_iterated_gadget3`, and
   `package_toSurfaceEmbedding`.
2. **Extremal attainment at $n = 10, 12, 6k + 4, 6k$**:
   - `exists_triangulation_ten_surfaceDiscrepancy_eq_two` ($\mathrm{disc}(T) = U(10) = B(10) = 2$);
   - `exists_triangulation_twelve_surfaceDiscrepancy_eq_two`
     ($\mathrm{disc}(T) = U(12) = 2 < 4 = B(12)$);
   - `exists_triangulation_six_mul_add_four_surfaceDiscrepancy_eq`
     ($\mathrm{disc}(T) = U(6k + 4) = B(6k + 4) = 2k \ge (6k + 4) / 3 - 2$ for all $k \ge 0$);
   - `exists_triangulation_six_mul_surfaceDiscrepancy_eq`
     ($\mathrm{disc}(T) = U(6k) = 2k - 2 = (6k) / 3 - 2$ for all $k \ge 1$).

## Main declarations

* `Papers.arxiv_2608_21585.exists_triangulation_ten_surfaceDiscrepancy_eq_two`,
  `Papers.arxiv_2608_21585.exists_triangulation_twelve_surfaceDiscrepancy_eq_two`,
  `Papers.arxiv_2608_21585.exists_triangulation_six_mul_add_four_surfaceDiscrepancy_eq`,
  `Papers.arxiv_2608_21585.exists_triangulation_six_mul_surfaceDiscrepancy_eq`.

## Source correspondence

Corresponds to `asayama_matsumoto_conj.tex` (`arXiv:2608.21585`):
* Section 1 (line 66, infinite lower-bound family with discrepancy at least $n / 3 - 2$):
  `exists_triangulation_six_mul_add_four_surfaceDiscrepancy_eq` and
  `exists_triangulation_six_mul_surfaceDiscrepancy_eq`.
* Section 3 (`\label{tab:census}`, lines 337--354, attainment of $U(10) = 2$ and $U(12) = 2$):
  `exists_triangulation_ten_surfaceDiscrepancy_eq_two` and
  `exists_triangulation_twelve_surfaceDiscrepancy_eq_two`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_21585

open SimpleGraph

/-! ### 1. Base Triangulations and Iterated Gadget Construction -/

section BaseGadgetsAndIteration

private lemma k4_four_faces :
    let G₄ := completeGraph (Fin 4)
    let P₄ := planarRotationCompleteGraphFin4
    ∃ (a₁ a₂ a₃ : Fin 4) (d₁ d₂ d₃ d_base : G₄.Dart),
      0 ≠ a₁ ∧ 0 ≠ a₂ ∧ 0 ≠ a₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ ∧
      (∀ x : Fin 4, x = 0 ∨ x = a₁ ∨ x = a₂ ∨ x = a₃) ∧
      d₁.fst = 0 ∧ d₁.snd = a₁ ∧ (P₄.facePerm d₁).fst = a₂ ∧
      d₂.fst = 0 ∧ d₂.snd = a₂ ∧ (P₄.facePerm d₂).fst = a₃ ∧
      d₃.fst = 0 ∧ d₃.snd = a₃ ∧ (P₄.facePerm d₃).fst = a₁ ∧
      d_base.fst = a₂ ∧ d_base.snd = a₁ ∧ (P₄.facePerm d_base).fst = a₃ := by
  classical
  let G₄ := completeGraph (Fin 4)
  let P₄ := planarRotationCompleteGraphFin4
  have hP₄ := isTriangularRotation_planarRotationCompleteGraphFin4
  let d₁ : G₄.Dart := ⟨(0, 1), by decide⟩
  let a₁ : Fin 4 := 1
  let a₂ : Fin 4 := (P₄.facePerm d₁).fst
  obtain ⟨_, _, _, _, h01, h02, h12⟩ := hP₄.triangle_of_dart d₁
  change (0 : Fin 4) ≠ a₁ at h01
  change (0 : Fin 4) ≠ a₂ at h02
  change a₁ ≠ a₂ at h12
  let S₃ : Finset (Fin 4) := {0, a₁, a₂}
  have hS₃_card : S₃.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have huniv_card : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  obtain ⟨a₃, -, ha₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S₃) (t := Finset.univ) (by omega)
  simp only [S₃, Finset.mem_insert, Finset.mem_singleton, not_or] at ha₃_not
  obtain ⟨h30, h31, h32⟩ := ha₃_not
  let S₄ : Finset (Fin 4) := {0, a₁, a₂, a₃}
  have hS₄_card : S₄.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, Ne.symm h30]),
      Finset.card_insert_of_notMem (by simp [h12, Ne.symm h31]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h32]), Finset.card_singleton]
  have hS₄_univ : S₄ = Finset.univ := Finset.eq_univ_of_card S₄ hS₄_card
  have hexh : ∀ x : Fin 4, x = 0 ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ := fun x ↦ by
    have hx : x ∈ S₄ := hS₄_univ ▸ Finset.mem_univ x
    simpa [S₄] using hx
  let d₂ : G₄.Dart := ⟨(0, a₂), h02⟩
  let d₃ : G₄.Dart := ⟨(0, a₃), Ne.symm h30⟩
  let d_base : G₄.Dart := ⟨(a₂, a₁), h12.symm⟩
  have hdart0 : ∀ e : G₄.Dart, e.fst = 0 → e = d₁ ∨ e = d₂ ∨ e = d₃ := fun e he0 ↦ by
    rcases hexh e.snd with hs0 | hs1 | hs2 | hs3
    · exact absurd (he0.trans hs0.symm) e.adj
    · exact .inl (Dart.ext _ _ (Prod.ext he0 hs1))
    · exact .inr (.inl (Dart.ext _ _ (Prod.ext he0 hs2)))
    · exact .inr (.inr (Dart.ext _ _ (Prod.ext he0 hs3)))
  have hrot1 : P₄.rot d₁ = d₂ :=
    Dart.ext _ _ (Prod.ext (P₄.fst_rot d₁) (rot_snd_eq_facePerm_fst P₄ d₁))
  have hrot2 : P₄.rot d₂ = d₃ := by
    rcases hdart0 (P₄.rot d₂) (P₄.fst_rot d₂) with hr1 | hr2 | hr3
    · exfalso
      have hinv1 : P₄.rot⁻¹ d₁ = d₂ := P₄.rot.injective (by simp [hr1])
      have hinv2 : P₄.rot⁻¹ d₂ = d₁ := P₄.rot.injective (by simp [hrot1])
      have hzpow : ∀ k : ℤ, (P₄.rot ^ k) d₁ = d₁ ∨ (P₄.rot ^ k) d₁ = d₂ := fun k ↦ by
        induction k using Int.induction_on with
        | zero => exact .inl rfl
        | succ m ih =>
          have hadd : (m : ℤ) + 1 = 1 + (m : ℤ) := by omega
          rw [hadd, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact .inr hrot1
          · exact .inl hr1
        | pred m ih =>
          have hsub : -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) := by omega
          rw [hsub, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact .inr hinv1
          · exact .inl hinv2
      obtain ⟨k, hk⟩ := P₄.sameCycle_of_fst_eq d₁ d₃ rfl
      rcases hzpow k with h | h <;> rw [hk] at h
      · exact h31 (congrArg (fun x : G₄.Dart ↦ x.snd) h)
      · exact h32 (congrArg (fun x : G₄.Dart ↦ x.snd) h)
    · exact absurd (P₄.rot.injective (hr2.trans hrot1.symm))
        (fun h ↦ h12 (congrArg (fun x : G₄.Dart ↦ x.snd) h.symm))
    · exact hr3
  have hfp2 : (P₄.facePerm d₂).fst = a₃ :=
    (rot_snd_eq_facePerm_fst P₄ d₂).symm.trans (congrArg (fun x : G₄.Dart ↦ x.snd) hrot2)
  have hrot3 : P₄.rot d₃ = d₁ := by
    rcases hdart0 (P₄.rot d₃) (P₄.fst_rot d₃) with hr1 | hr2 | hr3
    · exact hr1
    · exact absurd (P₄.rot.injective (hr2.trans hrot1.symm))
        (fun h ↦ h31 (congrArg (fun x : G₄.Dart ↦ x.snd) h))
    · exact absurd (P₄.rot.injective (hr3.trans hrot2.symm))
        (fun h ↦ h32 (congrArg (fun x : G₄.Dart ↦ x.snd) h))
  have hfp3 : (P₄.facePerm d₃).fst = a₁ :=
    (rot_snd_eq_facePerm_fst P₄ d₃).symm.trans (congrArg (fun x : G₄.Dart ↦ x.snd) hrot3)
  have hfp_base : (P₄.facePerm d_base).fst = a₃ := by
    obtain ⟨hbase2, _, _, _, _, hne_a₂, hne_a₁⟩ := hP₄.triangle_of_dart d_base
    rcases hexh (P₄.facePerm d_base).fst with h0 | h1 | h2 | h3
    · exfalso
      have heq : P₄.facePerm d_base = d₂ :=
        Dart.ext _ _ (Prod.ext h0 (P₄.facePerm_snd d_base))
      have ha₃_eq_a₁ : a₃ = a₁ := by
        rw [← hfp2, ← heq]
        exact hbase2
      exact h31 ha₃_eq_a₁
    · exact absurd h1.symm hne_a₁
    · exact absurd h2.symm hne_a₂
    · exact h3
  exact ⟨a₁, a₂, a₃, d₁, d₂, d₃, d_base, h01, h02, Ne.symm h30, h12, Ne.symm h32, Ne.symm h31,
    hexh, rfl, rfl, rfl, rfl, rfl, hfp2, rfl, rfl, hfp3, rfl, rfl, hfp_base⟩

private lemma card_filter_fin4_true {a₁ a₂ a₃ : Fin 4}
    (h01 : (0 : Fin 4) ≠ a₁) (h02 : (0 : Fin 4) ≠ a₂) (h03 : (0 : Fin 4) ≠ a₃)
    (h12 : a₁ ≠ a₂) (h23 : a₂ ≠ a₃) (h13 : a₁ ≠ a₃)
    (hexh : ∀ x : Fin 4, x = 0 ∨ x = a₁ ∨ x = a₂ ∨ x = a₃) (c : Fin 4 → Bool) :
    #{x : Fin 4 | c x = true} =
      (if c 0 = true then 1 else 0) + (if c a₁ = true then 1 else 0) +
        (if c a₂ = true then 1 else 0) + (if c a₃ = true then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, a₁, a₂, a₃} := by
    ext x; simp [hexh x]
  rw [Finset.card_filter, huniv,
    Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  omega

private lemma base7_bool_bound {ca₁ ca₂ ca₃ : Bool} {k₂ : ℕ}
    (hk₂_le : k₂ ≤ 1) (hk₂_zero : ca₂ = true ∧ ca₃ = true → k₂ = 0)
    (h_d₃ : ca₃ = false ∨ ca₁ = false) :
    let tot := 1 + (if ca₁ = true then 1 else 0) + (if ca₂ = true then 1 else 0) +
      (if ca₃ = true then 1 else 0) + k₂
    tot ≤ 4 ∧ (ca₁ = false ∨ ca₂ = false → tot ≤ 3) := by
  rcases (by omega : k₂ = 0 ∨ k₂ = 1) with rfl | rfl <;>
    cases ca₁ <;> cases ca₂ <;> cases ca₃ <;> simp_all

private lemma base9_bool_bound {ca₁ ca₂ ca₃ : Bool} {k₂ k₃ : ℕ}
    (hk₂_le : k₂ ≤ 1) (hk₂_zero : ca₂ = true ∧ ca₃ = true → k₂ = 0)
    (hk₃_le : k₃ ≤ 1) (hk₃_zero : ca₃ = true ∧ ca₁ = true → k₃ = 0)
    (h_base : ca₂ = false ∨ ca₁ = false ∨ ca₃ = false) :
    let tot := 1 + (if ca₁ = true then 1 else 0) + (if ca₂ = true then 1 else 0) +
      (if ca₃ = true then 1 else 0) + k₂ + k₃
    tot ≤ 5 ∧ (ca₁ = false ∨ ca₂ = false → tot ≤ 4) := by
  rcases (by omega : k₂ = 0 ∨ k₂ = 1) with rfl | rfl <;>
    rcases (by omega : k₃ = 0 ∨ k₃ = 1) with rfl | rfl <;>
    cases ca₁ <;> cases ca₂ <;> cases ca₃ <;> simp_all

private lemma lift3_inj {V : Type*} {u v : V}
    (h : (some (some (some u)) : Option (Option (Option V))) = some (some (some v))) : u = v :=
  Option.some.inj (Option.some.inj (Option.some.inj h))

private lemma lift2_inj {V : Type*} {u v : V}
    (h : (some (some u) : Option (Option V)) = some (some v)) : u = v :=
  Option.some.inj (Option.some.inj h)

private lemma apexGadgetInv_ofIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {P : G.PlanarRotation} {d₀ : G.Dart} {M : ℕ}
    (hinv : ApexGadgetInv P d₀ M) (e : G ≃g H) :
    ApexGadgetInv (P.ofIso e) (isoDartEquiv e d₀) M := by
  let ed : G.Dart ≃ H.Dart := isoDartEquiv e
  have hfp : ∀ d : G.Dart, (P.ofIso e).facePerm (ed d) = ed (P.facePerm d) := fun d ↦ by
    have h0 : (P.ofIso e).facePerm (ed d) = ed (P.facePerm (ed.symm (ed d))) :=
      Dart.ext _ _ (Prod.ext rfl rfl)
    rw [h0, ed.symm_apply_apply]
  rw [apexGadgetInv_iff]
  intro c hc hz
  rw [isPolychromaticAway_iff] at hc
  have hcard : #{w : W | c w = true} = #{v : V | (c ∘ e) v = true} := by
    refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, e.apply_symm_apply,
        true_and] at hw ⊢
      exact hw
    · simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hv ⊢
      exact hv
  have hc_old : IsPolychromaticAway P d₀ (c ∘ e) := by
    rw [isPolychromaticAway_iff]
    intro d hd0 hd1 hd2
    have he0 : ed d ≠ ed d₀ := ed.injective.ne hd0
    have he1 : ed d ≠ (P.ofIso e).facePerm (ed d₀) := by rw [hfp]; exact ed.injective.ne hd1
    have he2 : ed d ≠ (P.ofIso e).facePerm ((P.ofIso e).facePerm (ed d₀)) := by
      rw [hfp, hfp]; exact ed.injective.ne hd2
    have hdb := hc (ed d) he0 he1 he2
    rw [dartBichromatic_iff, tripleBichromatic_iff] at hdb ⊢
    rw [hfp d] at hdb
    exact hdb
  rw [apexGadgetInv_iff] at hinv
  obtain ⟨hM1, hM0⟩ := hinv (c ∘ e) hc_old hz
  rw [hcard]
  refine ⟨hM1, fun h_or ↦ hM0 ?_⟩
  rw [hfp d₀] at h_or
  exact h_or

private lemma exists_base_seven :
    ∃ (G : SimpleGraph (Fin 7)) (P : G.PlanarRotation) (d₀ : G.Dart),
      G.IsVertexConnected 3 ∧ P.IsTriangularRotation ∧ ApexGadgetInv P d₀ 3 := by
  have hP₄ := isTriangularRotation_planarRotationCompleteGraphFin4
  have h3₄ := isVertexConnected_three_completeGraph_fin4
  obtain ⟨a₁, a₂, a₃, d₁, d₂, d₃, -, h01, h02, h03, h12, h23, h13, hexh,
    hd₁_fst, hd₁_snd, hd₁_fp, hd₂_fst, hd₂_snd, hd₂_fp, hd₃_fst, hd₃_snd, hd₃_fp, -⟩ :=
    k4_four_faces
  have hd₁_ne₂ := ne_faceCycle_of_pair_ne hP₄ (d₀ := d₂) (d := d₁)
    (fun h ↦ h12 (hd₁_snd.symm.trans (h.2.trans hd₂_snd)))
    (fun h ↦ h03 (hd₁_fst.symm.trans (h.1.trans hd₂_fp)))
    (fun h ↦ h02 (hd₁_fst.symm.trans (h.1.trans hd₂_snd)))
  have hd₃_ne₂ := ne_faceCycle_of_pair_ne hP₄ (d₀ := d₂) (d := d₃)
    (fun h ↦ h23 (hd₂_snd.symm.trans (h.2.symm.trans hd₃_snd)))
    (fun h ↦ h03 (hd₃_fst.symm.trans (h.1.trans hd₂_fp)))
    (fun h ↦ h02 (hd₃_fst.symm.trans (h.1.trans hd₂_snd)))
  obtain ⟨G₇, P₇, _, liftD₃, hP₇, h3_pres, hlift₃, hout₃, -, hmodeA⟩ :=
    stellarGadget3_exists hP₄ d₂
  have h3₇ := h3_pres h3₄
  set lift3 := fun v : Fin 4 ↦ (some (some (some v)) : Option (Option (Option (Fin 4))))
  have hd₁'_fp : (P₇.facePerm (liftD₃ d₁)).fst = lift3 a₂ := by
    rw [hout₃ d₁ hd₁_ne₂.1 hd₁_ne₂.2.1 hd₁_ne₂.2.2, (hlift₃ _).1, hd₁_fp]
  have hd₃'_fp : (P₇.facePerm (liftD₃ d₃)).fst = lift3 a₁ := by
    rw [hout₃ d₃ hd₃_ne₂.1 hd₃_ne₂.2.1 hd₃_ne₂.2.2, (hlift₃ _).1, hd₃_fp]
  have hinv₇ : ApexGadgetInv P₇ (liftD₃ d₁) 3 := by
    rw [apexGadgetInv_iff]
    intro c hc hz
    rw [isPolychromaticAway_iff] at hc
    rw [(hlift₃ d₁).1, hd₁_fst] at hz
    have hz_d₂ : c (lift3 d₂.fst) = true := by rw [hd₂_fst]; exact hz
    obtain ⟨k₂, hk₂_split, hk₂_le, hk₂_zero⟩ :=
      hmodeA d₁ d₁ hd₁_ne₂.1 hd₁_ne₂.2.1 hd₁_ne₂.2.2 hd₁_ne₂.1 hd₁_ne₂.2.1 hd₁_ne₂.2.2 c
        (fun e h1 h2 h3 _ _ _ ↦ hc e h1 h2 h3) hz_d₂
    have hd₃'_ne₁ := ne_faceCycle_of_pair_ne hP₇ (d₀ := liftD₃ d₁) (d := liftD₃ d₃)
      (fun h ↦ h13 (hd₁_snd.symm.trans
        ((lift3_inj (((hlift₃ d₃).2.symm.trans h.2).trans (hlift₃ d₁).2)).symm.trans hd₃_snd)))
      (fun h ↦ h02 (hd₃_fst.symm.trans (lift3_inj ((hlift₃ d₃).1.symm.trans (h.1.trans hd₁'_fp)))))
      (fun h ↦ h01 (hd₃_fst.symm.trans
        ((lift3_inj (((hlift₃ d₃).1.symm.trans h.1).trans (hlift₃ d₁).2)).trans hd₁_snd)))
    have h_d₃ := hc (liftD₃ d₃) hd₃'_ne₁.1 hd₃'_ne₁.2.1 hd₃'_ne₁.2.2
    rw [dartBichromatic_iff, (hlift₃ d₃).1, (hlift₃ d₃).2, hd₃_fst, hd₃_snd, hd₃'_fp] at h_d₃
    have h_d₃_or := false_or_of_tripleBichromatic_true h_d₃ hz
    rw [hd₂_snd, hd₂_fp] at hk₂_zero
    have hc4 := card_filter_fin4_true h01 h02 h03 h12 h23 h13 hexh (fun v ↦ c (lift3 v))
    rw [hz] at hc4
    simp only [↓reduceIte] at hc4
    obtain ⟨hb4, hb3⟩ := base7_bool_bound hk₂_le hk₂_zero h_d₃_or
    rw [hk₂_split, hc4]
    refine ⟨hb4, fun h_or ↦ hb3 ?_⟩
    rw [(hlift₃ d₁).2, hd₁_snd, hd₁'_fp] at h_or
    exact h_or
  let eqv : Option (Option (Option (Fin 4))) ≃ Fin 7 :=
    Fintype.equivFinOfCardEq (by decide)
  let hiso := Iso.map eqv G₇
  exact ⟨_, _, isoDartEquiv hiso (liftD₃ d₁), hiso.symm.isVertexConnected_iff.mp h3₇,
    hP₇.ofIso hiso, apexGadgetInv_ofIso hinv₇ hiso⟩

private lemma exists_base_nine :
    ∃ (G : SimpleGraph (Fin 9)) (P : G.PlanarRotation) (d₀ : G.Dart),
      G.IsVertexConnected 3 ∧ P.IsTriangularRotation ∧ ApexGadgetInv P d₀ 4 := by
  have hP₄ := isTriangularRotation_planarRotationCompleteGraphFin4
  have h3₄ := isVertexConnected_three_completeGraph_fin4
  obtain ⟨a₁, a₂, a₃, d₁, d₂, d₃, d_base, h01, h02, h03, h12, h23, h13, hexh,
    hd₁_fst, hd₁_snd, hd₁_fp, hd₂_fst, hd₂_snd, hd₂_fp,
    hd₃_fst, hd₃_snd, hd₃_fp, hdb_fst, hdb_snd, hdb_fp⟩ := k4_four_faces
  have hd₁_ne₂ := ne_faceCycle_of_pair_ne hP₄ (d₀ := d₂) (d := d₁)
    (fun h ↦ h12 (hd₁_snd.symm.trans (h.2.trans hd₂_snd)))
    (fun h ↦ h03 (hd₁_fst.symm.trans (h.1.trans hd₂_fp)))
    (fun h ↦ h02 (hd₁_fst.symm.trans (h.1.trans hd₂_snd)))
  have hd₃_ne₂ := ne_faceCycle_of_pair_ne hP₄ (d₀ := d₂) (d := d₃)
    (fun h ↦ h23 (hd₂_snd.symm.trans (h.2.symm.trans hd₃_snd)))
    (fun h ↦ h03 (hd₃_fst.symm.trans (h.1.trans hd₂_fp)))
    (fun h ↦ h02 (hd₃_fst.symm.trans (h.1.trans hd₂_snd)))
  have hdb_ne₂ := ne_faceCycle_of_pair_ne hP₄ (d₀ := d₂) (d := d_base)
    (fun h ↦ h02 (hd₂_fst.symm.trans (h.1.symm.trans hdb_fst)))
    (fun h ↦ h01 (hd₂_fst.symm.trans (h.2.symm.trans hdb_snd)))
    (fun h ↦ h13 (hdb_snd.symm.trans (h.2.trans hd₂_fp)))
  obtain ⟨G₇, P₇, _, liftD₃, hP₇, h3_pres₇, hlift₃, hout₃, -, hmodeA⟩ :=
    stellarGadget3_exists hP₄ d₂
  have h3₇ := h3_pres₇ h3₄
  set lift3 := fun v : Fin 4 ↦ (some (some (some v)) : Option (Option (Option (Fin 4))))
  have hd₁'_fp : (P₇.facePerm (liftD₃ d₁)).fst = lift3 a₂ := by
    rw [hout₃ d₁ hd₁_ne₂.1 hd₁_ne₂.2.1 hd₁_ne₂.2.2, (hlift₃ _).1, hd₁_fp]
  have hd₃'_fp : (P₇.facePerm (liftD₃ d₃)).fst = lift3 a₁ := by
    rw [hout₃ d₃ hd₃_ne₂.1 hd₃_ne₂.2.1 hd₃_ne₂.2.2, (hlift₃ _).1, hd₃_fp]
  have hdb'_fp : (P₇.facePerm (liftD₃ d_base)).fst = lift3 a₃ := by
    rw [hout₃ d_base hdb_ne₂.1 hdb_ne₂.2.1 hdb_ne₂.2.2, (hlift₃ _).1, hdb_fp]
  have hd₁'_ne₃ := ne_faceCycle_of_pair_ne hP₇ (d₀ := liftD₃ d₃) (d := liftD₃ d₁)
    (fun h ↦ h13 (hd₁_snd.symm.trans
      ((lift3_inj (((hlift₃ d₁).2.symm.trans h.2).trans (hlift₃ d₃).2)).trans hd₃_snd)))
    (fun h ↦ h01 (hd₁_fst.symm.trans (lift3_inj ((hlift₃ d₁).1.symm.trans (h.1.trans hd₃'_fp)))))
    (fun h ↦ h03 (hd₁_fst.symm.trans
      ((lift3_inj (((hlift₃ d₁).1.symm.trans h.1).trans (hlift₃ d₃).2)).trans hd₃_snd)))
  have hdb'_ne₃ := ne_faceCycle_of_pair_ne hP₇ (d₀ := liftD₃ d₃) (d := liftD₃ d_base)
    (fun h ↦ h02 (hd₃_fst.symm.trans
      ((lift3_inj (((hlift₃ d_base).1.symm.trans h.1).trans (hlift₃ d₃).1)).symm.trans hdb_fst)))
    (fun h ↦ h01 (hd₃_fst.symm.trans
      ((lift3_inj (((hlift₃ d_base).2.symm.trans h.2).trans (hlift₃ d₃).1)).symm.trans hdb_snd)))
    (fun h ↦ h23 (hdb_fst.symm.trans
      ((lift3_inj (((hlift₃ d_base).1.symm.trans h.1).trans (hlift₃ d₃).2)).trans hd₃_snd)))
  obtain ⟨G₉, P₉, liftD₂, hP₉, h3_pres₉, hlift₂, hout₂, hgad₂⟩ :=
    stellarGadget2_exists hP₇ (liftD₃ d₃)
  have h3₉ := h3_pres₉ h3₇
  set lift2 := fun y : Option (Option (Option (Fin 4))) ↦
    (some (some y) : Option (Option (Option (Option (Option (Fin 4))))))
  have hd₁''_fp : (P₉.facePerm (liftD₂ (liftD₃ d₁))).fst = lift2 (lift3 a₂) := by
    rw [hout₂ _ hd₁'_ne₃.1 hd₁'_ne₃.2.1 hd₁'_ne₃.2.2, (hlift₂ _).1, hd₁'_fp]
  have hdb''_fp : (P₉.facePerm (liftD₂ (liftD₃ d_base))).fst = lift2 (lift3 a₃) := by
    rw [hout₂ _ hdb'_ne₃.1 hdb'_ne₃.2.1 hdb'_ne₃.2.2, (hlift₂ _).1, hdb'_fp]
  have hinv₉ : ApexGadgetInv P₉ (liftD₂ (liftD₃ d₁)) 4 := by
    rw [apexGadgetInv_iff]
    intro c hc hz
    rw [(hlift₂ _).1, (hlift₃ d₁).1, hd₁_fst] at hz
    have hz_d₃' : c (lift2 (liftD₃ d₃).fst) = true := by
      rw [(hlift₃ d₃).1, hd₃_fst]; exact hz
    obtain ⟨k₃, hk₃_split, hk₃_le, hk₃_zero⟩ :=
      hgad₂ (liftD₃ d₁) hd₁'_ne₃.1 hd₁'_ne₃.2.1 hd₁'_ne₃.2.2 c hc hz_d₃'
    rw [isPolychromaticAway_iff] at hc
    have hz_d₂ : (fun y ↦ c (lift2 y)) (lift3 d₂.fst) = true := by
      change c (lift2 (lift3 d₂.fst)) = true
      rwa [hd₂_fst]
    obtain ⟨k₂, hk₂_split, hk₂_le, hk₂_zero⟩ :=
      hmodeA d₁ d₃ hd₁_ne₂.1 hd₁_ne₂.2.1 hd₁_ne₂.2.2 hd₃_ne₂.1 hd₃_ne₂.2.1 hd₃_ne₂.2.2
        (fun y ↦ c (lift2 y))
        (fun e he10 he11 he12 he30 he31 he32 ↦ by
          have hel_ne := ne_faceCycle_of_pair_ne hP₉ (d₀ := liftD₂ (liftD₃ d₁)) (d := liftD₂ e)
            (fun h ↦ he10 (Dart.ext _ _ (Prod.ext
              (lift2_inj (((hlift₂ e).1.symm.trans h.1).trans (hlift₂ _).1))
              (lift2_inj (((hlift₂ e).2.symm.trans h.2).trans (hlift₂ _).2)))))
            (fun h ↦ he11 (Dart.ext _ _ (Prod.ext
              ((lift2_inj ((hlift₂ e).1.symm.trans (h.1.trans hd₁''_fp))).trans hd₁'_fp.symm)
              ((lift2_inj (((hlift₂ e).2.symm.trans h.2).trans (hlift₂ _).1)).trans
                (P₇.facePerm_snd (liftD₃ d₁)).symm))))
            (fun h ↦ he12 (Dart.ext _ _ (Prod.ext
              ((lift2_inj (((hlift₂ e).1.symm.trans h.1).trans (hlift₂ _).2)).trans
                (hP₇.triangle_of_dart (liftD₃ d₁)).1.symm)
              (((lift2_inj ((hlift₂ e).2.symm.trans (h.2.trans hd₁''_fp))).trans
                hd₁'_fp.symm).trans (P₇.facePerm_snd (P₇.facePerm (liftD₃ d₁))).symm))))
          have hdb_el := hc (liftD₂ e) hel_ne.1 hel_ne.2.1 hel_ne.2.2
          rw [dartBichromatic_iff, tripleBichromatic_iff] at hdb_el
          rw [(hlift₂ e).1, (hlift₂ e).2, hout₂ e he30 he31 he32, (hlift₂ _).1] at hdb_el
          rw [dartBichromatic_iff, tripleBichromatic_iff]
          exact hdb_el)
        hz_d₂
    have hdb''_ne₁ := ne_faceCycle_of_pair_ne hP₉
      (d₀ := liftD₂ (liftD₃ d₁)) (d := liftD₂ (liftD₃ d_base))
      (fun h ↦ h02 (hd₁_fst.symm.trans
        ((lift3_inj (((hlift₃ d_base).1.symm.trans
          (lift2_inj (((hlift₂ _).1.symm.trans h.1).trans (hlift₂ _).1))).trans
          (hlift₃ d₁).1)).symm.trans hdb_fst)))
      (fun h ↦ h01 (hd₁_fst.symm.trans
        ((lift3_inj (((hlift₃ d_base).2.symm.trans
          (lift2_inj (((hlift₂ _).2.symm.trans h.2).trans (hlift₂ _).1))).trans
          (hlift₃ d₁).1)).symm.trans hdb_snd)))
      (fun h ↦ h12 (hd₁_snd.symm.trans
        ((lift3_inj (((hlift₃ d_base).1.symm.trans
          (lift2_inj (((hlift₂ _).1.symm.trans h.1).trans (hlift₂ _).2))).trans
          (hlift₃ d₁).2)).symm.trans hdb_fst)))
    have h_db := hc (liftD₂ (liftD₃ d_base)) hdb''_ne₁.1 hdb''_ne₁.2.1 hdb''_ne₁.2.2
    rw [dartBichromatic_iff, (hlift₂ _).1, (hlift₂ _).2, (hlift₃ d_base).1, (hlift₃ d_base).2,
      hdb_fst, hdb_snd, hdb''_fp, tripleBichromatic_iff] at h_db
    rw [hd₂_snd, hd₂_fp] at hk₂_zero
    rw [(hlift₃ d₃).2, hd₃_snd, hd₃'_fp] at hk₃_zero
    have hc4 := card_filter_fin4_true h01 h02 h03 h12 h23 h13 hexh (fun v ↦ c (lift2 (lift3 v)))
    rw [hz] at hc4
    simp only [↓reduceIte] at hc4
    obtain ⟨hb5, hb4⟩ := base9_bool_bound hk₂_le hk₂_zero hk₃_le hk₃_zero h_db.2
    rw [hk₃_split, hk₂_split, hc4]
    refine ⟨hb5, fun h_or ↦ hb4 ?_⟩
    rw [(hlift₂ _).2, (hlift₃ d₁).2, hd₁_snd, hd₁''_fp] at h_or
    exact h_or
  let eqv : Option (Option (Option (Option (Option (Fin 4))))) ≃ Fin 9 :=
    Fintype.equivFinOfCardEq (by decide)
  let hiso := Iso.map eqv G₉
  exact ⟨_, _, isoDartEquiv hiso (liftD₂ (liftD₃ d₁)), hiso.symm.isVertexConnected_iff.mp h3₉,
    hP₉.ofIso hiso, apexGadgetInv_ofIso hinv₉ hiso⟩

private lemma exists_iterated_gadget3 {n M : ℕ} (hn : 3 ≤ n)
    (hbase : ∃ (G : SimpleGraph (Fin n)) (P : G.PlanarRotation) (d₀ : G.Dart),
      G.IsVertexConnected 3 ∧ P.IsTriangularRotation ∧ ApexGadgetInv P d₀ M)
    (t : ℕ) :
    ∃ (G : SimpleGraph (Fin (n + 3 * t))) (P : G.PlanarRotation),
      G.IsVertexConnected 3 ∧ P.IsTriangularRotation ∧
        (n + 3 * t) - 2 * (M + t) ≤ rotationDiscrepancy P := by
  have hstep : ∀ s : ℕ,
      ∃ (G : SimpleGraph (Fin (n + 3 * s))) (P : G.PlanarRotation) (d₀ : G.Dart),
        G.IsVertexConnected 3 ∧ P.IsTriangularRotation ∧ ApexGadgetInv P d₀ (M + s) := by
    intro s
    induction s with
    | zero => simpa using hbase
    | succ s ih =>
      obtain ⟨G, P, d₀, h3, hP, hinv⟩ := ih
      obtain ⟨G₃, P₃, d_out, _, hP₃, h3_pres, _, _, hinv_step, -⟩ := stellarGadget3_exists hP d₀
      have h3₃ := h3_pres h3
      have hinv₃ := hinv_step (M + s) hinv
      have hcard : Fintype.card (Option (Option (Option (Fin (n + 3 * s))))) =
          n + 3 * (s + 1) := by
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega
      let eqv := Fintype.equivFinOfCardEq hcard
      let hiso := Iso.map eqv G₃
      exact ⟨_, _, isoDartEquiv hiso d_out, hiso.symm.isVertexConnected_iff.mp h3₃,
        hP₃.ofIso hiso, by simpa [Nat.add_assoc] using apexGadgetInv_ofIso hinv₃ hiso⟩
  obtain ⟨G, P, d₀, h3, hP, hinv⟩ := hstep t
  have hconn : G.Connected := h3.connected (by decide)
  have hn3 : 3 ≤ Fintype.card (Fin (n + 3 * t)) := by rw [Fintype.card_fin]; omega
  have hne := rotationDiscrepancySet_nonempty hconn hP hn3
  refine ⟨G, P, h3, hP, le_rotationDiscrepancy_of_forall hne fun c hc ↦ ?_⟩
  have hdisc_of_true : ∀ c' : Fin (n + 3 * t) → Bool,
      IsRotationPolychromatic P c' → c' d₀.fst = true →
      (n + 3 * t) - 2 * (M + t) ≤ coloringDiscrepancy c' := by
    intro c' hc' hz
    obtain ⟨haway, hd₀_bi⟩ := isPolychromaticAway_of_isPolychromatic hc' d₀
    rw [dartBichromatic_iff] at hd₀_bi
    have h_or := false_or_of_tripleBichromatic_true hd₀_bi hz
    rw [apexGadgetInv_iff] at hinv
    have hle : #{v : Fin (n + 3 * t) | c' v = true} ≤ M + t := (hinv c' haway hz).2 h_or
    rw [coloringDiscrepancy_eq_card_sub_two_mul_min, Fintype.card_fin]
    have hmin : min #{v : Fin (n + 3 * t) | c' v = true}
        #{v : Fin (n + 3 * t) | c' v = false} ≤ M + t :=
      (min_le_left _ _).trans hle
    omega
  cases hz : c d₀.fst
  · rw [← coloringDiscrepancy_not c]
    exact hdisc_of_true (fun v ↦ !c v) (isRotationPolychromatic_not.mpr hc) (by simp [hz])
  · exact hdisc_of_true c hc hz

private lemma package_toSurfaceEmbedding {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (P : G.PlanarRotation) (h3 : G.IsVertexConnected 3) (hP : P.IsTriangularRotation) :
    ∃ Φ : G.SurfaceEmbedding.{0, 0},
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        surfaceDiscrepancy Φ = rotationDiscrepancy P := by
  have hconn : G.Connected := h3.connected (by decide)
  have hcard : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  let hne : Nonempty G.Dart := ⟨⟨(u, v), hadj⟩⟩
  let Φ : G.SurfaceEmbedding.{0, 0} := P.toSurfaceEmbedding hconn hne
  exact ⟨Φ, hconn, h3, hP.isTopologicallyPlanar hconn (by rwa [Nat.card_eq_fintype_card]),
    P.isOrientable_toSurfaceEmbedding hconn hne,
    P.genus_toSurfaceEmbedding hconn hne,
    P.isStrong_toSurfaceEmbedding hP hconn hne,
    P.sides_toSurfaceEmbedding_eq_three hP hconn hne,
    rotationDiscrepancy_toSurfaceEmbedding P hP hconn hne⟩

end BaseGadgetsAndIteration

/-! ### 2. Extremal Bound-Attaining Triangulations -/

section ExtremalFamilies

/-- Constructive attainment at `n = 10`: there exists a connected, `3`-vertex-connected,
topologically planar simple graph on `Fin 10` equipped with an orientable, strong, genus-`0`
closed 2-cell triangulation whose polychromatic discrepancy equals `2 = refinedBound 10 =
baselineBound 10`. -/
theorem exists_triangulation_ten_surfaceDiscrepancy_eq_two :
    ∃ (G : SimpleGraph (Fin 10)) (Φ : G.SurfaceEmbedding.{0, 0}),
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        surfaceDiscrepancy Φ = 2 ∧ refinedBound 10 = 2 ∧ baselineBound 10 = 2 := by
  obtain ⟨G, P, h3, hP, hlo⟩ := exists_iterated_gadget3 (by decide) exists_base_seven 1
  obtain ⟨Φ, hconn, _, htop, ho, hg, hs, htri, hdisc_eq⟩ :=
    package_toSurfaceEmbedding (by decide) P h3 hP
  have hrb : refinedBound 10 = 2 := by simpa using refinedBound_six_mul_add_four 1
  have hbb : baselineBound 10 = 2 := by simpa using baselineBound_six_mul_add_four 1
  have hup : surfaceDiscrepancy Φ ≤ refinedBound 10 := by
    simpa only [Fintype.card_fin] using
      surfaceDiscrepancy_le_refinedBound Φ hg htri (by simp) (by simp)
  exact ⟨G, Φ, hconn, h3, htop, ho, hg, hs, htri, by omega, hrb, hbb⟩

/-- Constructive attainment at `n = 12`: there exists a connected, `3`-vertex-connected,
topologically planar simple graph on `Fin 12` equipped with an orientable, strong, genus-`0`
closed 2-cell triangulation whose polychromatic discrepancy equals `2 = refinedBound 12`, strictly
below `baselineBound 12 = 4`. -/
theorem exists_triangulation_twelve_surfaceDiscrepancy_eq_two :
    ∃ (G : SimpleGraph (Fin 12)) (Φ : G.SurfaceEmbedding.{0, 0}),
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        surfaceDiscrepancy Φ = 2 ∧ refinedBound 12 = 2 ∧ baselineBound 12 = 4 := by
  obtain ⟨G, P, h3, hP, hlo⟩ := exists_iterated_gadget3 (by decide) exists_base_nine 1
  obtain ⟨Φ, hconn, _, htop, ho, hg, hs, htri, hdisc_eq⟩ :=
    package_toSurfaceEmbedding (by decide) P h3 hP
  have hrb : refinedBound 12 = 2 := by simpa using refinedBound_six_mul (by decide : 1 ≤ 2)
  have hbb : baselineBound 12 = 4 := by simpa using baselineBound_six_mul 2
  have hup : surfaceDiscrepancy Φ ≤ refinedBound 12 := by
    simpa only [Fintype.card_fin] using
      surfaceDiscrepancy_le_refinedBound Φ hg htri (by simp) (by simp)
  exact ⟨G, Φ, hconn, h3, htop, ho, hg, hs, htri, by omega, hrb, hbb⟩

/-- Infinite bound-attaining family at orders `n = 6 * k + 4`: for every `k : ℕ`, there exists a
connected, `3`-vertex-connected, topologically planar simple graph on `Fin (6 * k + 4)` equipped
with an orientable, strong, genus-`0` closed 2-cell triangulation attaining
`surfaceDiscrepancy Φ = 2 * k = refinedBound (6 * k + 4) = baselineBound (6 * k + 4)` and
`((6 * k + 4 : ℕ) : ℝ) / 3 - 2 ≤ (surfaceDiscrepancy Φ : ℝ)`. -/
theorem exists_triangulation_six_mul_add_four_surfaceDiscrepancy_eq (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (6 * k + 4))) (Φ : G.SurfaceEmbedding.{0, 0}),
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        surfaceDiscrepancy Φ = 2 * k ∧
        refinedBound (6 * k + 4) = 2 * k ∧
        baselineBound (6 * k + 4) = 2 * k ∧
        ((6 * k + 4 : ℕ) : ℝ) / 3 - 2 ≤ (surfaceDiscrepancy Φ : ℝ) := by
  have hrb : refinedBound (6 * k + 4) = 2 * k := refinedBound_six_mul_add_four k
  have hbb : baselineBound (6 * k + 4) = 2 * k := baselineBound_six_mul_add_four k
  cases k with
  | zero =>
    obtain ⟨Φ, hconn, h3, htop, ho, hg, hs, htri, _⟩ :=
      package_toSurfaceEmbedding (by decide) planarRotationCompleteGraphFin4
        isVertexConnected_three_completeGraph_fin4
        isTriangularRotation_planarRotationCompleteGraphFin4
    have h0 : surfaceDiscrepancy Φ = 0 :=
      surfaceDiscrepancy_eq_zero_of_card Φ hg htri (.inl (Fintype.card_fin 4))
    refine ⟨completeGraph (Fin 4), Φ, hconn, h3, htop, ho, hg, hs, htri, h0, hrb, hbb, ?_⟩
    rw [h0]
    norm_num
  | succ m =>
    obtain ⟨G₀, P₀, h3₀, hP₀, hlo₀⟩ :=
      exists_iterated_gadget3 (by decide) exists_base_seven (2 * m + 1)
    have hn_eq : 7 + 3 * (2 * m + 1) = 6 * (m + 1) + 4 := by omega
    let eqv : Fin (7 + 3 * (2 * m + 1)) ≃ Fin (6 * (m + 1) + 4) := finCongr hn_eq
    let hiso := Iso.map eqv G₀
    let P := P₀.ofIso hiso
    have h3 : (G₀.map eqv.toEmbedding).IsVertexConnected 3 :=
      hiso.symm.isVertexConnected_iff.mp h3₀
    have hP : P.IsTriangularRotation := hP₀.ofIso hiso
    have hp_eq : rotationDiscrepancy P = rotationDiscrepancy P₀ :=
      rotationDiscrepancy_ofIso P₀ hiso
    obtain ⟨Φ, hconn, _, htop, ho, hg, hs, htri, hdisc_eq⟩ :=
      package_toSurfaceEmbedding (by omega) P h3 hP
    have hup : surfaceDiscrepancy Φ ≤ refinedBound (6 * (m + 1) + 4) := by
      simpa only [Fintype.card_fin] using
        surfaceDiscrepancy_le_refinedBound Φ hg htri
          (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    have hdisc : surfaceDiscrepancy Φ = 2 * (m + 1) := by omega
    refine ⟨_, Φ, hconn, h3, htop, ho, hg, hs, htri, hdisc, hrb, hbb, ?_⟩
    rw [hdisc]
    push_cast
    linarith

/-- Infinite bound-attaining family at orders `n = 6 * k` (`1 ≤ k`): there exists a connected,
`3`-vertex-connected, topologically planar simple graph on `Fin (6 * k)` equipped with an
orientable, strong, genus-`0` closed 2-cell triangulation attaining
`surfaceDiscrepancy Φ = 2 * k - 2 = refinedBound (6 * k)` and
`(surfaceDiscrepancy Φ : ℝ) = ((6 * k : ℕ) : ℝ) / 3 - 2`. -/
theorem exists_triangulation_six_mul_surfaceDiscrepancy_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph (Fin (6 * k))) (Φ : G.SurfaceEmbedding.{0, 0}),
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar ∧
        Φ.IsOrientable ∧ Φ.genus = 0 ∧ Φ.IsStrong ∧ (∀ f : Φ.Face, Φ.sides f = 3) ∧
        surfaceDiscrepancy Φ = 2 * k - 2 ∧
        refinedBound (6 * k) = 2 * k - 2 ∧
        (surfaceDiscrepancy Φ : ℝ) = ((6 * k : ℕ) : ℝ) / 3 - 2 := by
  have hrb : refinedBound (6 * k) = 2 * k - 2 := refinedBound_six_mul hk
  rcases eq_or_lt_of_le hk with rfl | hgt
  · obtain ⟨G, P, _, hP, _, _, h3_opt⟩ := exists_triangulation_planarRotation (by decide : 3 ≤ 6)
    obtain ⟨Φ, hconn, h3, htop, ho, hg, hs, htri, _⟩ :=
      package_toSurfaceEmbedding (by decide) P (h3_opt (by decide)) hP
    have h0 : surfaceDiscrepancy Φ = 0 :=
      surfaceDiscrepancy_eq_zero_of_card Φ hg htri (.inr (.inl (Fintype.card_fin 6)))
    refine ⟨G, Φ, hconn, h3, htop, ho, hg, hs, htri, h0, hrb, ?_⟩
    rw [h0]
    norm_num
  · set m := k - 2
    have hk_eq : k = m + 2 := by omega
    obtain ⟨G₀, P₀, h3₀, hP₀, hlo₀⟩ :=
      exists_iterated_gadget3 (by decide) exists_base_nine (2 * m + 1)
    have hn_eq : 9 + 3 * (2 * m + 1) = 6 * k := by omega
    let eqv : Fin (9 + 3 * (2 * m + 1)) ≃ Fin (6 * k) := finCongr hn_eq
    let hiso := Iso.map eqv G₀
    let P := P₀.ofIso hiso
    have h3 : (G₀.map eqv.toEmbedding).IsVertexConnected 3 :=
      hiso.symm.isVertexConnected_iff.mp h3₀
    have hP : P.IsTriangularRotation := hP₀.ofIso hiso
    have hp_eq : rotationDiscrepancy P = rotationDiscrepancy P₀ :=
      rotationDiscrepancy_ofIso P₀ hiso
    obtain ⟨Φ, hconn, _, htop, ho, hg, hs, htri, hdisc_eq⟩ :=
      package_toSurfaceEmbedding (by omega) P h3 hP
    have hup : surfaceDiscrepancy Φ ≤ refinedBound (6 * k) := by
      simpa only [Fintype.card_fin] using
        surfaceDiscrepancy_le_refinedBound Φ hg htri
          (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    have hdisc : surfaceDiscrepancy Φ = 2 * k - 2 := by omega
    refine ⟨_, Φ, hconn, h3, htop, ho, hg, hs, htri, hdisc, hrb, ?_⟩
    rw [hdisc, hk_eq]
    have hsub : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    rw [hsub]
    push_cast
    ring

end ExtremalFamilies

end Papers.arxiv_2608_21585
