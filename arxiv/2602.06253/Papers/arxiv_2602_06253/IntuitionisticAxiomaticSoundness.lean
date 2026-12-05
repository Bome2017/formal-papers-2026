module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.FormulaContexts

/-!
# Intuitionistic Axiomatic Soundness of Labelled Proofs

Formalizes Section 7.4 of `arXiv:2602.06253v1`:
- local soundness for every inference rule of `ℓIKt2` (`lem:sound-id` through `cor:sound-cut`,
  assembling `lem:local-soundness`);
- soundness of the intuitionistic formula interpretation `lem:sequent-soundness-intuitionistic`
  (`treeLabIKt2_ifm_sound`, `labIKt2_ifm_sound`);
- axiomatic soundness `prop:axiomsoundness` (item 1): `labIKt2_axiomatic_soundness`.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Auxiliary Propositional and Polytree Helpers -/

private theorem ikt2_imp_flip {X Y Z : Formula}
    (hX : X.IsClosed) (hY : Y.IsClosed) (hZ : Z.IsClosed) :
    IKt2Provable ((X.imp (Y.imp Z)).imp (Y.imp (X.imp Z))) :=
  ikt2_imp_trans (.axS hX hY hZ) (ikt2_imp_left (.axK hY hX) (Formula.isClosed_imp hX hZ))

private theorem ikt2_imp_chain_comb {A B C D E : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed)
    (hD : D.IsClosed) (hE : E.IsClosed)
    (h1 : IKt2Provable (A.imp (B.imp C)))
    (h2 : IKt2Provable ((D.imp E).imp E)) :
    IKt2Provable ((D.imp B).imp ((C.imp E).imp (A.imp E))) := by
  have hCE : (C.imp E).IsClosed := Formula.isClosed_imp hC hE
  have hDB : (D.imp B).IsClosed := Formula.isClosed_imp hD hB
  have hDE : (D.imp E).IsClosed := Formula.isClosed_imp hD hE
  have hstep1 : IKt2Provable (A.imp ((D.imp B).imp ((C.imp E).imp (D.imp E)))) := by
    have hcomp1 : IKt2Provable (A.imp ((C.imp E).imp (B.imp E))) :=
      ikt2_imp_trans h1 (ikt2_imp_comp hB hC hE)
    have hcomp2 : IKt2Provable ((B.imp E).imp ((D.imp B).imp (D.imp E))) :=
      ikt2_imp_swap (ikt2_imp_comp hD hB hE)
    have hcomp3 : IKt2Provable (A.imp ((C.imp E).imp ((D.imp B).imp (D.imp E)))) :=
      ikt2_imp_trans hcomp1 (ikt2_imp_right hCE hcomp2)
    exact ikt2_imp_trans hcomp3 (ikt2_imp_flip hCE hDB hDE)
  have hstep2 : IKt2Provable (A.imp ((D.imp B).imp ((C.imp E).imp E))) :=
    ikt2_imp_trans hstep1 (ikt2_imp_right hDB (ikt2_imp_right hCE h2))
  exact ikt2_imp_trans (ikt2_imp_swap hstep2) (ikt2_imp_flip hA hCE hE)

private theorem polytree_edge_side {R : RelCtx} {v w z : WorldSym}
    (hR : IsPolytreeRel R) (hvw : ⟨v, w⟩ ∈ R) (hvz : Connected R v z) :
    Connected (relComponent R v w) z v ∨ Connected (relComponent R w v) z w := by
  rcases connected_relWithout_cases hR (Or.inl hvw) hvz with hvzW | ⟨_, hwzW⟩ | ⟨hvwW, _⟩
  · exact Or.inl (connected_relComponent_of_connected_relWithout hvzW (Connected.refl _ v)).symm
  · exact Or.inr (connected_relComponent_of_connected_relWithout
      (relWithout_comm R v w ▸ hwzW) (Connected.refl _ w)).symm
  · exact absurd hvwW (not_connected_relWithout hR (Or.inl hvw))

private theorem not_mem_relComponent_ne {R : RelCtx} {v w u : WorldSym}
    (hR : IsPolytreeRel R) (hvw : ⟨v, w⟩ ∈ R ∨ ⟨w, v⟩ ∈ R)
    (huv : Connected (relComponent R v w) u v) :
    w ∉ worldSymsRel (relComponent R v w) ∧ w ≠ u :=
  ⟨(not_mem_relComponent_other hR hvw (Connected.refl _ w)).1, fun heq =>
    not_connected_relWithout hR hvw (heq ▸ (huv.mono (relComponent_subset R v w)).symm)⟩

private theorem relComponent_insert_fresh_left {R : RelCtx} {v w : WorldSym}
    (hwR : w ∉ worldSymsRel R) (hv_conn : ∀ z ∈ worldSymsRel R, Connected R z v) :
    relComponent (insert ⟨v, w⟩ R) v w = R := by
  have hrw : relWithout (insert ⟨v, w⟩ R) v w = R := by
    ext a
    simp only [mem_relWithout, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haR, h1, _⟩
      · exact absurd rfl h1
      · exact haR
    · intro haR
      refine ⟨Or.inr haR, ?_, ?_⟩
      · rintro rfl; exact hwR (dst_mem_worldSymsRel haR)
      · rintro rfl; exact hwR (src_mem_worldSymsRel haR)
  ext a
  simp only [mem_relComponent, hrw]
  exact ⟨fun h => h.1, fun haR => ⟨haR, hv_conn a.src (src_mem_worldSymsRel haR)⟩⟩

private theorem relComponent_insert_fresh_right {R : RelCtx} {v w : WorldSym}
    (hwR : w ∉ worldSymsRel R) :
    relComponent (insert ⟨v, w⟩ R) w v = ∅ := by
  have hrw : relWithout (insert ⟨v, w⟩ R) w v = R := by
    ext a
    simp only [mem_relWithout, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haR, _, h2⟩
      · exact absurd rfl h2
      · exact haR
    · intro haR
      refine ⟨Or.inr haR, ?_, ?_⟩
      · rintro rfl; exact hwR (src_mem_worldSymsRel haR)
      · rintro rfl; exact hwR (dst_mem_worldSymsRel haR)
  ext a
  simp only [mem_relComponent, hrw, Finset.notMem_empty, iff_false, not_and]
  intro haR hconn
  have heq := (connected_not_mem_iff hwR).mp hconn.symm
  exact hwR (heq ▸ src_mem_worldSymsRel haR)

private theorem relComponent_insert_fresh_bwd_right {R : RelCtx} {u v : WorldSym}
    (huR : u ∉ worldSymsRel R) (hv_conn : ∀ z ∈ worldSymsRel R, Connected R z v) :
    relComponent (insert ⟨u, v⟩ R) v u = R := by
  have hrw : relWithout (insert ⟨u, v⟩ R) v u = R := by
    ext a
    simp only [mem_relWithout, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haR, _, h2⟩
      · exact absurd rfl h2
      · exact haR
    · intro haR
      refine ⟨Or.inr haR, ?_, ?_⟩
      · rintro rfl; exact huR (dst_mem_worldSymsRel haR)
      · rintro rfl; exact huR (src_mem_worldSymsRel haR)
  ext a
  simp only [mem_relComponent, hrw]
  exact ⟨fun h => h.1, fun haR => ⟨haR, hv_conn a.src (src_mem_worldSymsRel haR)⟩⟩

private theorem relComponent_insert_fresh_bwd_left {R : RelCtx} {u v : WorldSym}
    (huR : u ∉ worldSymsRel R) :
    relComponent (insert ⟨u, v⟩ R) u v = ∅ := by
  have hrw : relWithout (insert ⟨u, v⟩ R) u v = R := by
    ext a
    simp only [mem_relWithout, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haR, h1, _⟩
      · exact absurd rfl h1
      · exact haR
    · intro haR
      refine ⟨Or.inr haR, ?_, ?_⟩
      · rintro rfl; exact huR (src_mem_worldSymsRel haR)
      · rintro rfl; exact huR (dst_mem_worldSymsRel haR)
  ext a
  simp only [mem_relComponent, hrw, Finset.notMem_empty, iff_false, not_and]
  intro haR hconn
  have heq := (connected_not_mem_iff huR).mp hconn.symm
  exact huR (heq ▸ src_mem_worldSymsRel haR)

private theorem ikt2_lfm_empty_fresh {w : WorldSym} {Γ : Cedent} (hwΓ : w ∉ worldSymsCedent Γ) :
    IKt2Provable ((lfm w ∅ Γ).iff Formula.top) := by
  have hloc : localFormulas w Γ = [] := by
    cases h : localFormulas w Γ with
    | nil => rfl
    | cons A rest =>
      have hm : A ∈ localFormulas w Γ := h ▸ List.mem_cons_self
      exact absurd (world_mem_worldSymsCedent (mem_localFormulas.mp hm)) hwΓ
  have hfwd : fwdNeighbors w ∅ = [] := by
    cases h : fwdNeighbors w ∅ with
    | nil => rfl
    | cons x rest =>
      have hm : x ∈ fwdNeighbors w ∅ := h ▸ List.mem_cons_self
      exact absurd (mem_fwdNeighbors.mp hm) (Finset.notMem_empty _)
  have hbwd : bwdNeighbors w ∅ = [] := by
    cases h : bwdNeighbors w ∅ with
    | nil => rfl
    | cons x rest =>
      have hm : x ∈ bwdNeighbors w ∅ := h ▸ List.mem_cons_self
      exact absurd (mem_bwdNeighbors.mp hm) (Finset.notMem_empty _)
  rw [lfm_eq, hloc, hfwd, hbwd]
  simp only [List.map_nil, bigAnd_nil]
  have hT := Formula.isClosed_top
  exact ikt2_iff_trans (ikt2_and_top_l (Formula.isClosed_and hT hT)) (ikt2_and_top_l hT)

/-! ### Local Soundness Lemmas (Section 7.4, Lemmas `lem:sound-id`–`cor:sound-cut`) -/

/-- Lemma `lem:sound-id` (`labelled-proofs-axiomat.tex` L877): local soundness of `id`. -/
theorem sound_id {u v : WorldSym} {R : RelCtx} {A : Formula}
    (hR : IsPolytreeRel R) (hA : A.IsClosed) (huv : Connected R u v) :
    IKt2Provable (ifm u R {⟨v, A⟩} v A) := by
  have h0 : IsClosedCedent (0 : Cedent) := isClosedCedent_zero
  rcases fm_ctx hR h0 huv with ⟨F, hFcl, _, _, _, hFimp⟩
  have hiff : IKt2Provable ((ifm u R {⟨v, A⟩} v A).iff (F.impPlug (A.imp A))) := by
    simpa using hFimp A A hA hA
  exact .mp (ikt2_iff_mpr hiff) (ikt2_impCtx_nec hFcl (ikt2_imp_refl hA))

/-- Implication form of `lem:sound-weak` (`w_l`). -/
theorem sound_weak_imp {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R Γ w C).imp (ifm u R (⟨v, A⟩ ::ₘ Γ) w C)) := by
  rcases fm_ctx_two hR hΓ huv huw with ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
  have htop := ifm_cons_top_any (u := u) (v := v) (w := w) (A := C) hR hΓ hC huw
  have hstep : IKt2Provable ((F₂.conjPlug A).imp (F₂.conjPlug .top)) :=
    ikt2_conjCtx_map hF₂ (ikt2_imp_top hA)
  have hcomp : IKt2Provable (((F₂.conjPlug .top).imp (F₃.impPlug C)).imp
      ((F₂.conjPlug A).imp (F₃.impPlug C))) :=
    ikt2_imp_left hstep (F₃.isClosed_impPlug hF₃ hC)
  exact ikt2_imp_trans (ikt2_iff_mpr htop)
    (ikt2_imp_trans (ikt2_iff_mp (h1 .top C Formula.isClosed_top hC))
      (ikt2_imp_trans (ikt2_impCtx_map hF₁ hcomp) (ikt2_iff_mpr (h1 A C hA hC))))

/-- Lemma `lem:sound-weak` (`labelled-proofs-axiomat.tex` L892): local soundness of `w_l`. -/
theorem sound_weak {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w)
    (hprem : IKt2Provable (ifm u R Γ w C)) :
    IKt2Provable (ifm u R (⟨v, A⟩ ::ₘ Γ) w C) :=
  .mp (sound_weak_imp hR hΓ hA hC huv huw) hprem

/-- Implication form of iterated left weakening for a closed cedent `Γ'`. -/
theorem sound_weak_add_imp {u w : WorldSym} {R : RelCtx} {Γ Γ' : Cedent} {C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hΓ' : IsClosedCedent Γ') (hC : C.IsClosed)
    (hconn : ∀ lf ∈ Γ', Connected R u lf.world) (huw : Connected R u w) :
    IKt2Provable ((ifm u R Γ w C).imp (ifm u R (Γ' + Γ) w C)) := by
  induction Γ' using Multiset.induction_on with
  | empty => simpa using ikt2_imp_refl (isClosed_ifm hΓ hC)
  | cons lf Δ ih =>
    have hlf : lf.formula.IsClosed := (@isClosedCedent_cons lf Δ).mp hΓ' |>.1
    have hΔ : IsClosedCedent Δ := (@isClosedCedent_cons lf Δ).mp hΓ' |>.2
    have hΔconn : ∀ x ∈ Δ, Connected R u x.world := fun x hx =>
      hconn x (Multiset.mem_cons_of_mem hx)
    have hΔΓ : IsClosedCedent (Δ + Γ) := isClosedCedent_add.mpr ⟨hΔ, hΓ⟩
    rw [Multiset.cons_add]
    exact ikt2_imp_trans (ih hΔ hΔconn)
      (sound_weak_imp hR hΔΓ hlf hC (hconn lf (Multiset.mem_cons_self _ _)) huw)

/-- Iterated local soundness of left weakening for adding a whole closed cedent `Γ'`. -/
theorem sound_weak_add {u w : WorldSym} {R : RelCtx} {Γ Γ' : Cedent} {C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hΓ' : IsClosedCedent Γ') (hC : C.IsClosed)
    (hconn : ∀ lf ∈ Γ', Connected R u lf.world) (huw : Connected R u w)
    (hprem : IKt2Provable (ifm u R Γ w C)) :
    IKt2Provable (ifm u R (Γ' + Γ) w C) :=
  .mp (sound_weak_add_imp hR hΓ hΓ' hC hconn huw) hprem

/-- Implication form of `lem:sound-cntr` (`c_l`). -/
theorem sound_cntr_imp {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) w C).imp (ifm u R (⟨v, A⟩ ::ₘ Γ) w C)) := by
  rcases fm_ctx_two hR hΓ huv huw with ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
  have hand := ifm_cons_and_any (u := u) (v := v) (w := w) hR hΓ hA hA hC huw
  have hstep : IKt2Provable ((F₂.conjPlug A).imp (F₂.conjPlug (A.and A))) :=
    ikt2_conjCtx_map hF₂ (ikt2_and_diag hA)
  have hcomp : IKt2Provable (((F₂.conjPlug (A.and A)).imp (F₃.impPlug C)).imp
      ((F₂.conjPlug A).imp (F₃.impPlug C))) :=
    ikt2_imp_left hstep (F₃.isClosed_impPlug hF₃ hC)
  exact ikt2_imp_trans (ikt2_iff_mpr hand)
    (ikt2_imp_trans (ikt2_iff_mp (h1 (A.and A) C (Formula.isClosed_and hA hA) hC))
      (ikt2_imp_trans (ikt2_impCtx_map hF₁ hcomp) (ikt2_iff_mpr (h1 A C hA hC))))

/-- Lemma `lem:sound-cntr` (`labelled-proofs-axiomat.tex` L920): local soundness of `c_l`. -/
theorem sound_cntr {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w)
    (hprem : IKt2Provable (ifm u R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) w C)) :
    IKt2Provable (ifm u R (⟨v, A⟩ ::ₘ Γ) w C) :=
  .mp (sound_cntr_imp hR hΓ hA hC huv huw) hprem

/-- Implication form of `lem:sound-impr` (`→_r`). -/
theorem sound_impr_imp {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A B : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hB : B.IsClosed)
    (huv : Connected R u v) :
    IKt2Provable ((ifm u R (⟨v, A⟩ ::ₘ Γ) v B).imp (ifm u R Γ v (A.imp B))) := by
  rcases fm_ctx hR hΓ huv with ⟨F, _, _, _, hFifm, hFimp⟩
  exact ikt2_imp_trans (ikt2_iff_mp (hFimp A B hA hB))
    (ikt2_iff_mpr (hFifm (A.imp B) (Formula.isClosed_imp hA hB)))

/-- Lemma `lem:sound-impr` (`labelled-proofs-axiomat.tex` L950): local soundness of `→_r`. -/
theorem sound_impr {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A B : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hB : B.IsClosed)
    (huv : Connected R u v)
    (hprem : IKt2Provable (ifm u R (⟨v, A⟩ ::ₘ Γ) v B)) :
    IKt2Provable (ifm u R Γ v (A.imp B)) :=
  .mp (sound_impr_imp hR hΓ hA hB huv) hprem

/-- Implication form of `lem:sound-fal` (`∀_l`). -/
theorem sound_fal_imp {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.ClosedAt 1)
    (hB : B.IsClosed) (hC : C.IsClosed) (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R (⟨v, A.subst0 B⟩ ::ₘ Γ) w C).imp (ifm u R (⟨v, A.all⟩ ::ₘ Γ) w C)) := by
  rcases fm_ctx_two hR hΓ huv huw with ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
  have hsub : (A.subst0 B).IsClosed := Formula.isClosed_subst0 hA hB
  have hstep : IKt2Provable ((F₂.conjPlug A.all).imp (F₂.conjPlug (A.subst0 B))) :=
    ikt2_conjCtx_map hF₂ (.axCA hA hB)
  have hcomp : IKt2Provable (((F₂.conjPlug (A.subst0 B)).imp (F₃.impPlug C)).imp
      ((F₂.conjPlug A.all).imp (F₃.impPlug C))) :=
    ikt2_imp_left hstep (F₃.isClosed_impPlug hF₃ hC)
  exact ikt2_imp_trans (ikt2_iff_mp (h1 (A.subst0 B) C hsub hC))
    (ikt2_imp_trans (ikt2_impCtx_map hF₁ hcomp)
      (ikt2_iff_mpr (h1 A.all C (Formula.isClosed_all hA) hC)))

/-- Lemma `lem:sound-fal` (`labelled-proofs-axiomat.tex` L973): local soundness of `∀_l`. -/
theorem sound_fal {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.ClosedAt 1)
    (hB : B.IsClosed) (hC : C.IsClosed) (huv : Connected R u v) (huw : Connected R u w)
    (hprem : IKt2Provable (ifm u R (⟨v, A.subst0 B⟩ ::ₘ Γ) w C)) :
    IKt2Provable (ifm u R (⟨v, A.all⟩ ::ₘ Γ) w C) :=
  .mp (sound_fal_imp hR hΓ hA hB hC huv huw) hprem

/-- Lemma `lem:sound-far` (`labelled-proofs-axiomat.tex` L1000): local soundness of `∀_r`. -/
theorem sound_far {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula} {P : ℕ}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.ClosedAt 1)
    (hPΓ : P ∉ propSymsCedent Γ) (hPA : P ∉ A.propSyms) (huv : Connected R u v)
    (hprem : IKt2Provable (ifm u R Γ v (A.subst0 (.prop P)))) :
    IKt2Provable (ifm u R Γ v A.all) := by
  rcases fm_ctx hR hΓ huv with ⟨F, hFcl, hFps, _, hFifm, _⟩
  have hAP : (A.subst0 (.prop P)).IsClosed := Formula.isClosed_subst0 hA trivial
  have hprem' : IKt2Provable (F.impPlug (A.subst0 (.prop P))) :=
    .mp (ikt2_iff_mp (hFifm (A.subst0 (.prop P)) hAP)) hprem
  have hsub : (F.impPlug A).subst0 (.prop P) = F.impPlug (A.subst0 (.prop P)) :=
    F.impPlug_subst0 hFcl A (.prop P)
  have hPF : P ∉ (F.impPlug A).propSyms := by
    rw [F.propSyms_impPlug]; simp only [Finset.mem_union, not_or]
    exact ⟨fun hm => hPΓ (hFps hm), hPA⟩
  have hgen : IKt2Provable (F.impPlug A).all :=
    .gen P (F.closedAt_impPlug hFcl hA) hPF (hsub.symm ▸ hprem')
  have hpush : IKt2Provable (F.impPlug A.all) :=
    .mp (ikt2_impCtx_gen hFcl hA) hgen
  exact .mp (ikt2_iff_mpr (hFifm A.all (Formula.isClosed_all hA))) hpush

/-- Implication form of `lem:sound-boxl` (`□_l` case). -/
theorem sound_boxl_imp {u v w x : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (hvw : ⟨v, w⟩ ∈ R) (huv : Connected R u v) (hux : Connected R u x) :
    IKt2Provable ((ifm u R (⟨w, A⟩ ::ₘ Γ) x C).imp (ifm u R (⟨v, A.box⟩ ::ₘ Γ) x C)) := by
  have hRv : IsPolytreeRel (relComponent R v w) := isPolytreeRel_relComponent hR
  have hRw : IsPolytreeRel (relComponent R w v) := isPolytreeRel_relComponent hR
  have hΓA : IsClosedCedent (⟨w, A⟩ ::ₘ Γ) := (@isClosedCedent_cons ⟨w, A⟩ Γ).mpr ⟨hA, hΓ⟩
  have hΓB : IsClosedCedent (⟨v, A.box⟩ ::ₘ Γ) :=
    (@isClosedCedent_cons ⟨v, A.box⟩ Γ).mpr ⟨Formula.isClosed_box hA, hΓ⟩
  have hwnot : w ∉ worldSymsRel (relComponent R v w) ∧ w ≠ v :=
    not_mem_relComponent_other hR (Or.inl hvw) (Connected.refl _ w)
  have hvnot : v ∉ worldSymsRel (relComponent R w v) ∧ v ≠ w :=
    not_mem_relComponent_other hR (Or.inr hvw) (Connected.refl _ v)
  rcases polytree_edge_side hR hvw huv.symm with huv_v | huw_w <;>
    rcases polytree_edge_side hR hvw (huv.symm.trans hux) with hxv_v | hxw_w
  · -- Case (u on v-side, x on v-side)
    have hwnot_u := not_mem_relComponent_ne hR (Or.inl hvw) huv_v
    have hDcl : (lfm w (relComponent R w v) Γ).IsClosed := isClosed_lfm _ _ hΓ
    have hcol1 := ifm_collapse_fwd hR hΓA hC hvw huv_v hxv_v.symm
    have hcol2 := ifm_collapse_fwd hR hΓB hC hvw huv_v hxv_v.symm
    rw [Multiset.cons_swap, ifm_cons_not_mem hwnot_u.2 hwnot_u.1] at hcol1
    rw [lfm_cons_not_mem hvnot.2 hvnot.1] at hcol2
    rcases fm_ctx_two hRv hΓ huv_v (huv_v.trans hxv_v.symm) with
      ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
    have hL1 := lfm_cons_here (u := w) (R := relComponent R w v) hRw hΓ hA
    have hcore : IKt2Provable (((lfm w (relComponent R w v) Γ).dia.and A.box).imp
        ((lfm w (relComponent R w v) Γ).and A).dia) :=
      ikt2_imp_trans (ikt2_iff_mp (ikt2_and_comm (Formula.isClosed_dia hDcl)
        (Formula.isClosed_box hA)))
        (ikt2_imp_trans (ikt2_box_and_dia hA hDcl)
          (ikt2_dia_map (ikt2_iff_mp (ikt2_and_comm hA hDcl))))
    have hstep := ikt2_imp_trans hcore (ikt2_iff_mpr (ikt2_iff_dia_congr hL1))
    have hand := ifm_cons_and_any (u := u) (v := v) (w := x) hRv hΓ
      (Formula.isClosed_dia hDcl) (Formula.isClosed_box hA) hC (huv_v.trans hxv_v.symm)
    exact ikt2_imp_trans (ikt2_iff_mp hcol1)
      (ikt2_imp_trans (ikt2_iff_mp (h1 _ C (Formula.isClosed_dia (isClosed_lfm _ _ hΓA)) hC))
        (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_left (ikt2_conjCtx_map hF₂ hstep)
          (F₃.isClosed_impPlug hF₃ hC)))
          (ikt2_imp_trans (ikt2_iff_mpr (h1 _ C (Formula.isClosed_and (Formula.isClosed_dia hDcl)
            (Formula.isClosed_box hA)) hC))
            (ikt2_imp_trans (ikt2_iff_mp hand) (ikt2_iff_mpr hcol2)))))
  · -- Case (u on v-side, x on w-side)
    have hwnot_u := not_mem_relComponent_ne hR (Or.inl hvw) huv_v
    rw [ifm_cross_fwd hR hvw huv_v hxw_w.symm, ifm_cons_not_mem hwnot_u.2 hwnot_u.1,
      ifm_cross_fwd hR hvw huv_v hxw_w.symm, ifm_cons_not_mem hvnot.2 hvnot.1]
    rcases ifm_root_cons hRw hΓ hxw_w.symm with ⟨D, F₂, hD, hF₂, hrootA, hroot⟩
    rcases fm_ctx hRv hΓ huv_v with ⟨F₁, hF₁, _, _, hF₁ifm, hF₁imp⟩
    have hGcl : (F₂.impPlug C).IsClosed := F₂.isClosed_impPlug hF₂ hC
    have h1 := ikt2_iff_box_congr (hrootA A C hA hC)
    have h2 := ikt2_iff_box_congr (hroot C hC)
    have hcur : IKt2Provable (((D.and A).imp (F₂.impPlug C)).imp (A.imp (D.imp (F₂.impPlug C)))) :=
      ikt2_imp_trans (ikt2_and_curry hD hA hGcl) (ikt2_imp_flip hD hA hGcl)
    have hbox : IKt2Provable (((D.and A).imp (F₂.impPlug C)).box.imp
        (A.box.imp (D.imp (F₂.impPlug C)).box)) :=
      ikt2_imp_trans (ikt2_box_map hcur) (.axDBox hA (Formula.isClosed_imp hD hGcl))
    exact ikt2_imp_trans
      (ikt2_iff_mp (hF₁ifm _ (Formula.isClosed_box (isClosed_ifm hΓA hC))))
      (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_trans (ikt2_iff_mp h1)
        (ikt2_imp_trans hbox (ikt2_imp_right (Formula.isClosed_box hA) (ikt2_iff_mpr h2)))))
        (ikt2_iff_mpr (hF₁imp A.box _ (Formula.isClosed_box hA)
          (Formula.isClosed_box (isClosed_ifm hΓ hC)))))
  · -- Case (u on w-side, x on v-side)
    have hvnot_u := not_mem_relComponent_ne hR (Or.inr hvw) huw_w
    rw [ifm_cross_bwd hR hvw huw_w hxv_v.symm, ifm_cons_not_mem hwnot.2 hwnot.1,
      ifm_cross_bwd hR hvw huw_w hxv_v.symm, ifm_cons_not_mem hvnot_u.2 hvnot_u.1]
    rcases ifm_root_cons hRv hΓ hxv_v.symm with ⟨D, F₂, hD, hF₂, hrootB, hroot⟩
    rcases fm_ctx hRw hΓ huw_w with ⟨F₁, hF₁, _, _, hF₁ifm, hF₁imp⟩
    have hGcl : (F₂.impPlug C).IsClosed := F₂.isClosed_impPlug hF₂ hC
    have h1 := ikt2_iff_bbox_congr (hroot C hC)
    have h2 := ikt2_iff_bbox_congr (hrootB A.box C (Formula.isClosed_box hA) hC)
    have hstep1 : IKt2Provable ((A.imp (D.imp (F₂.impPlug C)).bbox).imp
        (A.box.bdia.imp (D.imp (F₂.impPlug C)).bbox)) :=
      ikt2_imp_left (.axAdjBdiaBox hA) (Formula.isClosed_bbox (Formula.isClosed_imp hD hGcl))
    have hstep2 : IKt2Provable ((A.box.bdia.imp (D.imp (F₂.impPlug C)).bbox).imp
        (A.box.imp (D.imp (F₂.impPlug C))).bbox) :=
      ikt2_bdia_imp_bbox (Formula.isClosed_box hA) (Formula.isClosed_imp hD hGcl)
    have hstep3 : IKt2Provable ((A.box.imp (D.imp (F₂.impPlug C))).bbox.imp
        ((D.and A.box).imp (F₂.impPlug C)).bbox) :=
      ikt2_bbox_map (ikt2_imp_trans (ikt2_imp_flip (Formula.isClosed_box hA) hD hGcl)
        (ikt2_and_uncurry hD (Formula.isClosed_box hA) hGcl))
    exact ikt2_imp_trans
      (ikt2_iff_mp (hF₁imp A _ hA (Formula.isClosed_bbox (isClosed_ifm hΓ hC))))
      (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_trans (ikt2_imp_right hA (ikt2_iff_mp h1))
        (ikt2_imp_trans hstep1 (ikt2_imp_trans hstep2 (ikt2_imp_trans hstep3 (ikt2_iff_mpr h2))))))
        (ikt2_iff_mpr (hF₁ifm _ (Formula.isClosed_bbox (isClosed_ifm hΓB hC)))))
  · -- Case (u on w-side, x on w-side)
    have hvnot_u := not_mem_relComponent_ne hR (Or.inr hvw) huw_w
    have hDcl : (lfm v (relComponent R v w) Γ).IsClosed := isClosed_lfm _ _ hΓ
    have hcol1 := ifm_collapse_bwd hR hΓA hC hvw huw_w hxw_w.symm
    have hcol2 := ifm_collapse_bwd hR hΓB hC hvw huw_w hxw_w.symm
    rw [lfm_cons_not_mem hwnot.2 hwnot.1] at hcol1
    rw [Multiset.cons_swap, ifm_cons_not_mem hvnot_u.2 hvnot_u.1] at hcol2
    rcases fm_ctx_two hRw hΓ huw_w (huw_w.trans hxw_w.symm) with
      ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
    have hand := ifm_cons_and_any (u := u) (v := w) (w := x) hRw hΓ
      (Formula.isClosed_bdia hDcl) hA hC (huw_w.trans hxw_w.symm)
    have hcore1 : IKt2Provable (((lfm v (relComponent R v w) Γ).and A.box).bdia.imp
        (lfm v (relComponent R v w) Γ).bdia) :=
      ikt2_bdia_map (ikt2_and_elim_l hDcl (Formula.isClosed_box hA))
    have hcore2 : IKt2Provable (((lfm v (relComponent R v w) Γ).and A.box).bdia.imp A) :=
      ikt2_imp_trans (ikt2_bdia_map (ikt2_and_elim_r hDcl (Formula.isClosed_box hA)))
        (.axAdjBdiaBox hA)
    have hcore : IKt2Provable (((lfm v (relComponent R v w) Γ).and A.box).bdia.imp
        ((lfm v (relComponent R v w) Γ).bdia.and A)) :=
      ikt2_and_intro_imp hcore1 hcore2
    have hL2 := lfm_cons_here (u := v) (R := relComponent R v w) hRv hΓ (Formula.isClosed_box hA)
    have hstep : IKt2Provable ((lfm v (relComponent R v w) (⟨v, A.box⟩ ::ₘ Γ)).bdia.imp
        ((lfm v (relComponent R v w) Γ).bdia.and A)) :=
      ikt2_imp_trans (ikt2_iff_mp (ikt2_iff_bdia_congr hL2)) hcore
    exact ikt2_imp_trans (ikt2_iff_mp hcol1)
      (ikt2_imp_trans (ikt2_iff_mpr hand)
        (ikt2_imp_trans (ikt2_iff_mp (h1 _ C (Formula.isClosed_and (Formula.isClosed_bdia hDcl) hA)
          hC))
          (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_left (ikt2_conjCtx_map hF₂ hstep)
            (F₃.isClosed_impPlug hF₃ hC)))
            (ikt2_imp_trans (ikt2_iff_mpr (h1 _ C (Formula.isClosed_bdia (isClosed_lfm _ _ hΓB))
              hC)) (ikt2_iff_mpr hcol2)))))

/-- Lemma `lem:sound-boxl` (`labelled-proofs-axiomat.tex` L1023, `□_l` case): local soundness of
`□_l` across all four relative positions of `u` and `x` with respect to `⟨v, w⟩ ∈ R`. -/
theorem sound_boxl {u v w x : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (hvw : ⟨v, w⟩ ∈ R) (huv : Connected R u v) (hux : Connected R u x)
    (hprem : IKt2Provable (ifm u R (⟨w, A⟩ ::ₘ Γ) x C)) :
    IKt2Provable (ifm u R (⟨v, A.box⟩ ::ₘ Γ) x C) :=
  .mp (sound_boxl_imp hR hΓ hA hC hvw huv hux) hprem

/-- Implication form of `lem:sound-boxl` (`■_l` case). -/
theorem sound_bboxl_imp {u w v x : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (hwv : ⟨w, v⟩ ∈ R) (huv : Connected R u v) (hux : Connected R u x) :
    IKt2Provable ((ifm u R (⟨w, A⟩ ::ₘ Γ) x C).imp (ifm u R (⟨v, A.bbox⟩ ::ₘ Γ) x C)) := by
  have hRw : IsPolytreeRel (relComponent R w v) := isPolytreeRel_relComponent hR
  have hRv : IsPolytreeRel (relComponent R v w) := isPolytreeRel_relComponent hR
  have hΓA : IsClosedCedent (⟨w, A⟩ ::ₘ Γ) := (@isClosedCedent_cons ⟨w, A⟩ Γ).mpr ⟨hA, hΓ⟩
  have hΓB : IsClosedCedent (⟨v, A.bbox⟩ ::ₘ Γ) :=
    (@isClosedCedent_cons ⟨v, A.bbox⟩ Γ).mpr ⟨Formula.isClosed_bbox hA, hΓ⟩
  have hvnot : v ∉ worldSymsRel (relComponent R w v) ∧ v ≠ w :=
    not_mem_relComponent_other hR (Or.inl hwv) (Connected.refl _ v)
  have hwnot : w ∉ worldSymsRel (relComponent R v w) ∧ w ≠ v :=
    not_mem_relComponent_other hR (Or.inr hwv) (Connected.refl _ w)
  have huw : Connected R u w := huv.trans (Connected.rel hwv).symm
  rcases polytree_edge_side hR hwv huw.symm with huw_w | huv_v <;>
    rcases polytree_edge_side hR hwv (huw.symm.trans hux) with hxw_w | hxv_v
  · -- Case (u on w-side, x on w-side)
    have hvnot_u := not_mem_relComponent_ne hR (Or.inl hwv) huw_w
    have hDcl : (lfm v (relComponent R v w) Γ).IsClosed := isClosed_lfm _ _ hΓ
    have hcol1 := ifm_collapse_fwd hR hΓA hC hwv huw_w hxw_w.symm
    have hcol2 := ifm_collapse_fwd hR hΓB hC hwv huw_w hxw_w.symm
    rw [lfm_cons_not_mem hwnot.2 hwnot.1] at hcol1
    rw [Multiset.cons_swap, ifm_cons_not_mem hvnot_u.2 hvnot_u.1] at hcol2
    rcases fm_ctx_two hRw hΓ huw_w (huw_w.trans hxw_w.symm) with
      ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
    have hand := ifm_cons_and_any (u := u) (v := w) (w := x) hRw hΓ
      (Formula.isClosed_dia hDcl) hA hC (huw_w.trans hxw_w.symm)
    have hcore1 : IKt2Provable (((lfm v (relComponent R v w) Γ).and A.bbox).dia.imp
        (lfm v (relComponent R v w) Γ).dia) :=
      ikt2_dia_map (ikt2_and_elim_l hDcl (Formula.isClosed_bbox hA))
    have hcore2 : IKt2Provable (((lfm v (relComponent R v w) Γ).and A.bbox).dia.imp A) :=
      ikt2_imp_trans (ikt2_dia_map (ikt2_and_elim_r hDcl (Formula.isClosed_bbox hA)))
        (.axAdjDiaBBox hA)
    have hcore : IKt2Provable (((lfm v (relComponent R v w) Γ).and A.bbox).dia.imp
        ((lfm v (relComponent R v w) Γ).dia.and A)) :=
      ikt2_and_intro_imp hcore1 hcore2
    have hL2 := lfm_cons_here (u := v) (R := relComponent R v w) hRv hΓ (Formula.isClosed_bbox hA)
    have hstep : IKt2Provable ((lfm v (relComponent R v w) (⟨v, A.bbox⟩ ::ₘ Γ)).dia.imp
        ((lfm v (relComponent R v w) Γ).dia.and A)) :=
      ikt2_imp_trans (ikt2_iff_mp (ikt2_iff_dia_congr hL2)) hcore
    exact ikt2_imp_trans (ikt2_iff_mp hcol1)
      (ikt2_imp_trans (ikt2_iff_mpr hand)
        (ikt2_imp_trans (ikt2_iff_mp (h1 _ C (Formula.isClosed_and (Formula.isClosed_dia hDcl) hA)
          hC))
          (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_left (ikt2_conjCtx_map hF₂ hstep)
            (F₃.isClosed_impPlug hF₃ hC)))
            (ikt2_imp_trans (ikt2_iff_mpr (h1 _ C (Formula.isClosed_dia (isClosed_lfm _ _ hΓB))
              hC)) (ikt2_iff_mpr hcol2)))))
  · -- Case (u on w-side, x on v-side)
    have hvnot_u := not_mem_relComponent_ne hR (Or.inl hwv) huw_w
    rw [ifm_cross_fwd hR hwv huw_w hxv_v.symm, ifm_cons_not_mem hwnot.2 hwnot.1,
      ifm_cross_fwd hR hwv huw_w hxv_v.symm, ifm_cons_not_mem hvnot_u.2 hvnot_u.1]
    rcases ifm_root_cons hRv hΓ hxv_v.symm with ⟨D, F₂, hD, hF₂, hrootB, hroot⟩
    rcases fm_ctx hRw hΓ huw_w with ⟨F₁, hF₁, _, _, hF₁ifm, hF₁imp⟩
    have hGcl : (F₂.impPlug C).IsClosed := F₂.isClosed_impPlug hF₂ hC
    have h1 := ikt2_iff_box_congr (hroot C hC)
    have h2 := ikt2_iff_box_congr (hrootB A.bbox C (Formula.isClosed_bbox hA) hC)
    have hstep1 : IKt2Provable ((A.imp (D.imp (F₂.impPlug C)).box).imp
        (A.bbox.dia.imp (D.imp (F₂.impPlug C)).box)) :=
      ikt2_imp_left (.axAdjDiaBBox hA) (Formula.isClosed_box (Formula.isClosed_imp hD hGcl))
    have hstep2 : IKt2Provable ((A.bbox.dia.imp (D.imp (F₂.impPlug C)).box).imp
        (A.bbox.imp (D.imp (F₂.impPlug C))).box) :=
      ikt2_dia_imp_box (Formula.isClosed_bbox hA) (Formula.isClosed_imp hD hGcl)
    have hstep3 : IKt2Provable ((A.bbox.imp (D.imp (F₂.impPlug C))).box.imp
        ((D.and A.bbox).imp (F₂.impPlug C)).box) :=
      ikt2_box_map (ikt2_imp_trans (ikt2_imp_flip (Formula.isClosed_bbox hA) hD hGcl)
        (ikt2_and_uncurry hD (Formula.isClosed_bbox hA) hGcl))
    exact ikt2_imp_trans
      (ikt2_iff_mp (hF₁imp A _ hA (Formula.isClosed_box (isClosed_ifm hΓ hC))))
      (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_trans (ikt2_imp_right hA (ikt2_iff_mp h1))
        (ikt2_imp_trans hstep1 (ikt2_imp_trans hstep2 (ikt2_imp_trans hstep3 (ikt2_iff_mpr h2))))))
        (ikt2_iff_mpr (hF₁ifm _ (Formula.isClosed_box (isClosed_ifm hΓB hC)))))
  · -- Case (u on v-side, x on w-side)
    have hwnot_u := not_mem_relComponent_ne hR (Or.inr hwv) huv_v
    rw [ifm_cross_bwd hR hwv huv_v hxw_w.symm, ifm_cons_not_mem hwnot_u.2 hwnot_u.1,
      ifm_cross_bwd hR hwv huv_v hxw_w.symm, ifm_cons_not_mem hvnot.2 hvnot.1]
    rcases ifm_root_cons hRw hΓ hxw_w.symm with ⟨D, F₂, hD, hF₂, hrootA, hroot⟩
    rcases fm_ctx hRv hΓ huv_v with ⟨F₁, hF₁, _, _, hF₁ifm, hF₁imp⟩
    have hGcl : (F₂.impPlug C).IsClosed := F₂.isClosed_impPlug hF₂ hC
    have h1 := ikt2_iff_bbox_congr (hrootA A C hA hC)
    have h2 := ikt2_iff_bbox_congr (hroot C hC)
    have hcur : IKt2Provable (((D.and A).imp (F₂.impPlug C)).imp (A.imp (D.imp (F₂.impPlug C)))) :=
      ikt2_imp_trans (ikt2_and_curry hD hA hGcl) (ikt2_imp_flip hD hA hGcl)
    have hbbox : IKt2Provable (((D.and A).imp (F₂.impPlug C)).bbox.imp
        (A.bbox.imp (D.imp (F₂.impPlug C)).bbox)) :=
      ikt2_imp_trans (ikt2_bbox_map hcur) (.axDBBox hA (Formula.isClosed_imp hD hGcl))
    exact ikt2_imp_trans
      (ikt2_iff_mp (hF₁ifm _ (Formula.isClosed_bbox (isClosed_ifm hΓA hC))))
      (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_trans (ikt2_iff_mp h1)
        (ikt2_imp_trans hbbox (ikt2_imp_right (Formula.isClosed_bbox hA) (ikt2_iff_mpr h2)))))
        (ikt2_iff_mpr (hF₁imp A.bbox _ (Formula.isClosed_bbox hA)
          (Formula.isClosed_bbox (isClosed_ifm hΓ hC)))))
  · -- Case (u on v-side, x on v-side)
    have hwnot_u := not_mem_relComponent_ne hR (Or.inr hwv) huv_v
    have hDcl : (lfm w (relComponent R w v) Γ).IsClosed := isClosed_lfm _ _ hΓ
    have hcol1 := ifm_collapse_bwd hR hΓA hC hwv huv_v hxv_v.symm
    have hcol2 := ifm_collapse_bwd hR hΓB hC hwv huv_v hxv_v.symm
    rw [Multiset.cons_swap, ifm_cons_not_mem hwnot_u.2 hwnot_u.1] at hcol1
    rw [lfm_cons_not_mem hvnot.2 hvnot.1] at hcol2
    rcases fm_ctx_two hRv hΓ huv_v (huv_v.trans hxv_v.symm) with
      ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, _⟩
    have hL1 := lfm_cons_here (u := w) (R := relComponent R w v) hRw hΓ hA
    have hcore : IKt2Provable (((lfm w (relComponent R w v) Γ).bdia.and A.bbox).imp
        ((lfm w (relComponent R w v) Γ).and A).bdia) :=
      ikt2_imp_trans (ikt2_iff_mp (ikt2_and_comm (Formula.isClosed_bdia hDcl)
        (Formula.isClosed_bbox hA)))
        (ikt2_imp_trans (ikt2_bbox_and_bdia hA hDcl)
          (ikt2_bdia_map (ikt2_iff_mp (ikt2_and_comm hA hDcl))))
    have hstep := ikt2_imp_trans hcore (ikt2_iff_mpr (ikt2_iff_bdia_congr hL1))
    have hand := ifm_cons_and_any (u := u) (v := v) (w := x) hRv hΓ
      (Formula.isClosed_bdia hDcl) (Formula.isClosed_bbox hA) hC (huv_v.trans hxv_v.symm)
    exact ikt2_imp_trans (ikt2_iff_mp hcol1)
      (ikt2_imp_trans (ikt2_iff_mp (h1 _ C (Formula.isClosed_bdia (isClosed_lfm _ _ hΓA)) hC))
        (ikt2_imp_trans (ikt2_impCtx_map hF₁ (ikt2_imp_left (ikt2_conjCtx_map hF₂ hstep)
          (F₃.isClosed_impPlug hF₃ hC)))
          (ikt2_imp_trans (ikt2_iff_mpr (h1 _ C (Formula.isClosed_and (Formula.isClosed_bdia hDcl)
            (Formula.isClosed_bbox hA)) hC))
            (ikt2_imp_trans (ikt2_iff_mp hand) (ikt2_iff_mpr hcol2)))))

/-- Lemma `lem:sound-boxl` (`labelled-proofs-axiomat.tex` L1023, `■_l` case): local soundness of
`■_l` across all four relative positions of `u` and `x` with respect to `⟨w, v⟩ ∈ R`. -/
theorem sound_bboxl {u w v x : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (hwv : ⟨w, v⟩ ∈ R) (huv : Connected R u v) (hux : Connected R u x)
    (hprem : IKt2Provable (ifm u R (⟨w, A⟩ ::ₘ Γ) x C)) :
    IKt2Provable (ifm u R (⟨v, A.bbox⟩ ::ₘ Γ) x C) :=
  .mp (sound_bboxl_imp hR hΓ hA hC hwv huv hux) hprem

/-- Implication form of `lem:sound-boxr` (`□_r` case). -/
theorem sound_boxr_imp {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hR' : IsPolytreeRel (insert ⟨v, w⟩ R))
    (hΓ : IsClosedCedent Γ) (hA : A.IsClosed)
    (hwR : w ∉ worldSymsRel R) (hwΓ : w ∉ worldSymsCedent Γ)
    (hv_conn : ∀ z ∈ worldSymsRel R, Connected R z v) (huv : Connected R u v) :
    IKt2Provable ((ifm u (insert ⟨v, w⟩ R) Γ w A).imp (ifm u R Γ v A.box)) := by
  have hcomp_v := relComponent_insert_fresh_left hwR hv_conn
  have hcomp_w := relComponent_insert_fresh_right (v := v) hwR
  have huv' : Connected (relComponent (insert ⟨v, w⟩ R) v w) u v := by rw [hcomp_v]; exact huv
  have hww' : Connected (relComponent (insert ⟨v, w⟩ R) w v) w w := Connected.refl _ w
  have hcross := ifm_cross_fwd (u := u) (v := v) (w := w) (x := w) (Γ := Γ) (C := A) hR'
    (Finset.mem_insert_self _ _) huv' hww'
  rw [hcomp_v, hcomp_w] at hcross
  rw [hcross, ifm_self]
  have hT := ikt2_lfm_empty_fresh hwΓ
  have htopA : IKt2Provable (((lfm w ∅ Γ).imp A).iff A) :=
    ikt2_iff_trans (ikt2_iff_imp_congr hT (ikt2_iff_refl hA))
      (ikt2_iff_intro (ikt2_imp_mp_left ikt2_top hA) (.axK hA Formula.isClosed_top))
  exact ikt2_iff_mp (ifm_iff_congr hR hΓ huv (ikt2_iff_box_congr htopA))

/-- Lemma `lem:sound-boxr` (`labelled-proofs-axiomat.tex` L1152, `□_r` case): local soundness of
`□_r`. -/
theorem sound_boxr {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hR' : IsPolytreeRel (insert ⟨v, w⟩ R))
    (hΓ : IsClosedCedent Γ) (hA : A.IsClosed)
    (hwR : w ∉ worldSymsRel R) (hwΓ : w ∉ worldSymsCedent Γ)
    (hv_conn : ∀ z ∈ worldSymsRel R, Connected R z v) (huv : Connected R u v)
    (hprem : IKt2Provable (ifm u (insert ⟨v, w⟩ R) Γ w A)) :
    IKt2Provable (ifm u R Γ v A.box) :=
  .mp (sound_boxr_imp hR hR' hΓ hA hwR hwΓ hv_conn huv) hprem

/-- Implication form of `lem:sound-boxr` (`■_r` case). -/
theorem sound_bboxr_imp {u w v : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hR' : IsPolytreeRel (insert ⟨w, v⟩ R))
    (hΓ : IsClosedCedent Γ) (hA : A.IsClosed)
    (hwR : w ∉ worldSymsRel R) (hwΓ : w ∉ worldSymsCedent Γ)
    (hv_conn : ∀ z ∈ worldSymsRel R, Connected R z v) (huv : Connected R u v) :
    IKt2Provable ((ifm u (insert ⟨w, v⟩ R) Γ w A).imp (ifm u R Γ v A.bbox)) := by
  have hcomp_v := relComponent_insert_fresh_bwd_right hwR hv_conn
  have hcomp_w := relComponent_insert_fresh_bwd_left (v := v) hwR
  have huv' : Connected (relComponent (insert ⟨w, v⟩ R) v w) u v := by rw [hcomp_v]; exact huv
  have hww' : Connected (relComponent (insert ⟨w, v⟩ R) w v) w w := Connected.refl _ w
  have hcross := ifm_cross_bwd (u := u) (v := w) (w := v) (x := w) (Γ := Γ) (C := A) hR'
    (Finset.mem_insert_self _ _) huv' hww'
  rw [hcomp_v, hcomp_w] at hcross
  rw [hcross, ifm_self]
  have hT := ikt2_lfm_empty_fresh hwΓ
  have htopA : IKt2Provable (((lfm w ∅ Γ).imp A).iff A) :=
    ikt2_iff_trans (ikt2_iff_imp_congr hT (ikt2_iff_refl hA))
      (ikt2_iff_intro (ikt2_imp_mp_left ikt2_top hA) (.axK hA Formula.isClosed_top))
  exact ikt2_iff_mp (ifm_iff_congr hR hΓ huv (ikt2_iff_bbox_congr htopA))

/-- Lemma `lem:sound-boxr` (`labelled-proofs-axiomat.tex` L1152, `■_r` case): local soundness of
`■_r`. -/
theorem sound_bboxr {u w v : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hR' : IsPolytreeRel (insert ⟨w, v⟩ R))
    (hΓ : IsClosedCedent Γ) (hA : A.IsClosed)
    (hwR : w ∉ worldSymsRel R) (hwΓ : w ∉ worldSymsCedent Γ)
    (hv_conn : ∀ z ∈ worldSymsRel R, Connected R z v) (huv : Connected R u v)
    (hprem : IKt2Provable (ifm u (insert ⟨w, v⟩ R) Γ w A)) :
    IKt2Provable (ifm u R Γ v A.bbox) :=
  .mp (sound_bboxr_imp hR hR' hΓ hA hwR hwΓ hv_conn huv) hprem

/-- Implication form of `lem:sound-implad` (additive `→_l`). -/
theorem sound_impl_add_imp {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ)
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R Γ v A).imp
      ((ifm u R (⟨v, B⟩ ::ₘ Γ) w C).imp (ifm u R (⟨v, A.imp B⟩ ::ₘ Γ) w C))) := by
  rcases fm_ctx_two hR hΓ huv huw with ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, h2⟩
  have htop := ifm_cons_top_any (u := u) (v := w) (w := v) (A := A) hR hΓ hA huv
  have hfs : IKt2Provable ((F₂.conjPlug (A.imp B)).imp
      ((F₂.impPlug A).imp (F₂.conjPlug B))) := ikt2_ctx_fsDiaBox hF₂ hA hB
  have hint : IKt2Provable (((F₃.conjPlug .top).imp (F₃.impPlug C)).imp (F₃.impPlug C)) :=
    ikt2_imp_trans (ikt2_ctx_interDiaBox hF₃ Formula.isClosed_top hC)
      (ikt2_impCtx_map hF₃ (ikt2_imp_mp_left ikt2_top hC))
  have hcomb := ikt2_imp_chain_comb
    (F₂.isClosed_conjPlug hF₂ (Formula.isClosed_imp hA hB))
    (F₂.isClosed_impPlug hF₂ hA) (F₂.isClosed_conjPlug hF₂ hB)
    (F₃.isClosed_conjPlug hF₃ Formula.isClosed_top) (F₃.isClosed_impPlug hF₃ hC)
    hfs hint
  have hP1c := Formula.isClosed_imp (F₃.isClosed_conjPlug hF₃ Formula.isClosed_top)
    (F₂.isClosed_impPlug hF₂ hA)
  have hP2c := Formula.isClosed_imp (F₂.isClosed_conjPlug hF₂ hB) (F₃.isClosed_impPlug hF₃ hC)
  have hCc := Formula.isClosed_imp (F₂.isClosed_conjPlug hF₂ (Formula.isClosed_imp hA hB))
    (F₃.isClosed_impPlug hF₃ hC)
  have hcore : IKt2Provable ((F₁.impPlug ((F₃.conjPlug .top).imp (F₂.impPlug A))).imp
      ((F₁.impPlug ((F₂.conjPlug B).imp (F₃.impPlug C))).imp
        (F₁.impPlug ((F₂.conjPlug (A.imp B)).imp (F₃.impPlug C))))) :=
    ikt2_imp_trans
      (IKt2Provable.mp (ikt2_impCtx_kBox hF₁ hP1c (Formula.isClosed_imp hP2c hCc))
        (ikt2_impCtx_nec hF₁ hcomb))
      (ikt2_impCtx_kBox hF₁ hP2c hCc)
  have heq1 : IKt2Provable ((ifm u R Γ v A).imp
      (F₁.impPlug ((F₃.conjPlug .top).imp (F₂.impPlug A)))) :=
    ikt2_imp_trans (ikt2_iff_mpr htop) (ikt2_iff_mp (h2 A .top hA Formula.isClosed_top))
  have heq2 : IKt2Provable (((F₁.impPlug ((F₂.conjPlug B).imp (F₃.impPlug C))).imp
        (F₁.impPlug ((F₂.conjPlug (A.imp B)).imp (F₃.impPlug C)))).imp
      ((ifm u R (⟨v, B⟩ ::ₘ Γ) w C).imp (ifm u R (⟨v, A.imp B⟩ ::ₘ Γ) w C))) :=
    ikt2_imp_congr (ikt2_iff_mp (h1 B C hB hC))
      (ikt2_iff_mpr (h1 (A.imp B) C (Formula.isClosed_imp hA hB) hC))
  exact ikt2_imp_trans heq1 (ikt2_imp_trans hcore heq2)

/-- Lemma `lem:sound-implad` (`labelled-proofs-axiomat.tex` L1172): additive local soundness of
`→_l`. -/
theorem sound_impl_add {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ)
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w)
    (hprem1 : IKt2Provable (ifm u R Γ v A))
    (hprem2 : IKt2Provable (ifm u R (⟨v, B⟩ ::ₘ Γ) w C)) :
    IKt2Provable (ifm u R (⟨v, A.imp B⟩ ::ₘ Γ) w C) :=
  .mp (.mp (sound_impl_add_imp hR hΓ hA hB hC huv huw) hprem1) hprem2

/-- Implication form of `cor:sound-impl` (context-splitting `→_l`). -/
theorem sound_impl_imp {u v w : WorldSym} {R : RelCtx} {Γ Γ' : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hΓ' : IsClosedCedent Γ')
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed)
    (hconnΓ : ∀ lf ∈ Γ, Connected R u lf.world) (hconnΓ' : ∀ lf ∈ Γ', Connected R u lf.world)
    (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R Γ v A).imp
      ((ifm u R (⟨v, B⟩ ::ₘ Γ') w C).imp (ifm u R (⟨v, A.imp B⟩ ::ₘ (Γ + Γ')) w C))) := by
  have hw1 : IKt2Provable ((ifm u R Γ v A).imp (ifm u R (Γ + Γ') v A)) := by
    rw [add_comm]
    exact sound_weak_add_imp hR hΓ hΓ' hA hconnΓ' huv
  have hw2 : IKt2Provable ((ifm u R (⟨v, B⟩ ::ₘ Γ') w C).imp
      (ifm u R (⟨v, B⟩ ::ₘ (Γ + Γ')) w C)) := by
    have hsw : ⟨v, B⟩ ::ₘ (Γ + Γ') = Γ + (⟨v, B⟩ ::ₘ Γ') := by rw [Multiset.add_cons]
    rw [hsw]
    exact sound_weak_add_imp hR ((@isClosedCedent_cons ⟨v, B⟩ Γ').mpr ⟨hB, hΓ'⟩) hΓ hC hconnΓ huw
  have hadd := sound_impl_add_imp hR (isClosedCedent_add.mpr ⟨hΓ, hΓ'⟩) hA hB hC huv huw
  have hCcl : (ifm u R (⟨v, A.imp B⟩ ::ₘ (Γ + Γ')) w C).IsClosed :=
    isClosed_ifm ((@isClosedCedent_cons ⟨v, A.imp B⟩ _).mpr
      ⟨Formula.isClosed_imp hA hB, isClosedCedent_add.mpr ⟨hΓ, hΓ'⟩⟩) hC
  exact ikt2_imp_trans hw1 (ikt2_imp_trans hadd (ikt2_imp_left hw2 hCcl))

/-- Corollary `cor:sound-impl` (`labelled-proofs-axiomat.tex` L1223): context-splitting local
soundness of `→_l`. -/
theorem sound_impl {u v w : WorldSym} {R : RelCtx} {Γ Γ' : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hΓ' : IsClosedCedent Γ')
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed)
    (hconnΓ : ∀ lf ∈ Γ, Connected R u lf.world) (hconnΓ' : ∀ lf ∈ Γ', Connected R u lf.world)
    (huv : Connected R u v) (huw : Connected R u w)
    (hprem1 : IKt2Provable (ifm u R Γ v A))
    (hprem2 : IKt2Provable (ifm u R (⟨v, B⟩ ::ₘ Γ') w C)) :
    IKt2Provable (ifm u R (⟨v, A.imp B⟩ ::ₘ (Γ + Γ')) w C) :=
  .mp (.mp (sound_impl_imp hR hΓ hΓ' hA hB hC hconnΓ hconnΓ' huv huw) hprem1) hprem2

/-- Implication form of `lem:sound-cutadd` (additive `cut`). -/
theorem sound_cut_add_imp {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R Γ v A).imp
      ((ifm u R (⟨v, A⟩ ::ₘ Γ) w C).imp (ifm u R Γ w C))) := by
  rcases fm_ctx_two hR hΓ huv huw with ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, h1, h2⟩
  have htop1 := ifm_cons_top_any (u := u) (v := w) (w := v) (A := A) hR hΓ hA huv
  have htop2 := ifm_cons_top_any (u := u) (v := v) (w := w) (A := C) hR hΓ hC huw
  have htop_imp_A : IKt2Provable (Formula.top.imp (A.imp A)) :=
    .mp (.axK (Formula.isClosed_imp hA hA) Formula.isClosed_top) (ikt2_imp_refl hA)
  have hfs : IKt2Provable ((F₂.conjPlug .top).imp ((F₂.impPlug A).imp (F₂.conjPlug A))) :=
    ikt2_imp_trans (ikt2_conjCtx_map hF₂ htop_imp_A) (ikt2_ctx_fsDiaBox hF₂ hA hA)
  have hint : IKt2Provable (((F₃.conjPlug .top).imp (F₃.impPlug C)).imp (F₃.impPlug C)) :=
    ikt2_imp_trans (ikt2_ctx_interDiaBox hF₃ Formula.isClosed_top hC)
      (ikt2_impCtx_map hF₃ (ikt2_imp_mp_left ikt2_top hC))
  have hcomb := ikt2_imp_chain_comb
    (F₂.isClosed_conjPlug hF₂ Formula.isClosed_top)
    (F₂.isClosed_impPlug hF₂ hA) (F₂.isClosed_conjPlug hF₂ hA)
    (F₃.isClosed_conjPlug hF₃ Formula.isClosed_top) (F₃.isClosed_impPlug hF₃ hC)
    hfs hint
  have hP1c := Formula.isClosed_imp (F₃.isClosed_conjPlug hF₃ Formula.isClosed_top)
    (F₂.isClosed_impPlug hF₂ hA)
  have hP2c := Formula.isClosed_imp (F₂.isClosed_conjPlug hF₂ hA) (F₃.isClosed_impPlug hF₃ hC)
  have hCc := Formula.isClosed_imp (F₂.isClosed_conjPlug hF₂ Formula.isClosed_top)
    (F₃.isClosed_impPlug hF₃ hC)
  have hcore : IKt2Provable ((F₁.impPlug ((F₃.conjPlug .top).imp (F₂.impPlug A))).imp
      ((F₁.impPlug ((F₂.conjPlug A).imp (F₃.impPlug C))).imp
        (F₁.impPlug ((F₂.conjPlug .top).imp (F₃.impPlug C))))) :=
    ikt2_imp_trans
      (IKt2Provable.mp (ikt2_impCtx_kBox hF₁ hP1c (Formula.isClosed_imp hP2c hCc))
        (ikt2_impCtx_nec hF₁ hcomb))
      (ikt2_impCtx_kBox hF₁ hP2c hCc)
  have heq1 : IKt2Provable ((ifm u R Γ v A).imp
      (F₁.impPlug ((F₃.conjPlug .top).imp (F₂.impPlug A)))) :=
    ikt2_imp_trans (ikt2_iff_mpr htop1) (ikt2_iff_mp (h2 A .top hA Formula.isClosed_top))
  have heq2 : IKt2Provable (((F₁.impPlug ((F₂.conjPlug A).imp (F₃.impPlug C))).imp
        (F₁.impPlug ((F₂.conjPlug .top).imp (F₃.impPlug C)))).imp
      ((ifm u R (⟨v, A⟩ ::ₘ Γ) w C).imp (ifm u R Γ w C))) :=
    ikt2_imp_congr (ikt2_iff_mp (h1 A C hA hC))
      (ikt2_imp_trans (ikt2_iff_mpr (h1 .top C Formula.isClosed_top hC)) (ikt2_iff_mp htop2))
  exact ikt2_imp_trans heq1 (ikt2_imp_trans hcore heq2)

/-- Lemma `lem:sound-cutadd` (`labelled-proofs-axiomat.tex` L1233): additive local soundness of
`cut`. -/
theorem sound_cut_add {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hC : C.IsClosed)
    (huv : Connected R u v) (huw : Connected R u w)
    (hprem1 : IKt2Provable (ifm u R Γ v A))
    (hprem2 : IKt2Provable (ifm u R (⟨v, A⟩ ::ₘ Γ) w C)) :
    IKt2Provable (ifm u R Γ w C) :=
  .mp (.mp (sound_cut_add_imp hR hΓ hA hC huv huw) hprem1) hprem2

/-- Implication form of `cor:sound-cut` (context-splitting `cut`). -/
theorem sound_cut_imp {u v w : WorldSym} {R : RelCtx} {Γ Γ' : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hΓ' : IsClosedCedent Γ')
    (hA : A.IsClosed) (hC : C.IsClosed)
    (hconnΓ : ∀ lf ∈ Γ, Connected R u lf.world) (hconnΓ' : ∀ lf ∈ Γ', Connected R u lf.world)
    (huv : Connected R u v) (huw : Connected R u w) :
    IKt2Provable ((ifm u R Γ v A).imp
      ((ifm u R (⟨v, A⟩ ::ₘ Γ') w C).imp (ifm u R (Γ + Γ') w C))) := by
  have hw1 : IKt2Provable ((ifm u R Γ v A).imp (ifm u R (Γ + Γ') v A)) := by
    rw [add_comm]
    exact sound_weak_add_imp hR hΓ hΓ' hA hconnΓ' huv
  have hw2 : IKt2Provable ((ifm u R (⟨v, A⟩ ::ₘ Γ') w C).imp
      (ifm u R (⟨v, A⟩ ::ₘ (Γ + Γ')) w C)) := by
    have hsw : ⟨v, A⟩ ::ₘ (Γ + Γ') = Γ + (⟨v, A⟩ ::ₘ Γ') := by rw [Multiset.add_cons]
    rw [hsw]
    exact sound_weak_add_imp hR ((@isClosedCedent_cons ⟨v, A⟩ Γ').mpr ⟨hA, hΓ'⟩) hΓ hC hconnΓ huw
  have hadd := sound_cut_add_imp hR (isClosedCedent_add.mpr ⟨hΓ, hΓ'⟩) hA hC huv huw
  have hCcl : (ifm u R (Γ + Γ') w C).IsClosed :=
    isClosed_ifm (isClosedCedent_add.mpr ⟨hΓ, hΓ'⟩) hC
  exact ikt2_imp_trans hw1 (ikt2_imp_trans hadd (ikt2_imp_left hw2 hCcl))

/-- Corollary `cor:sound-cut` (`labelled-proofs-axiomat.tex` L1293): context-splitting local
soundness of `cut`. -/
theorem sound_cut {u v w : WorldSym} {R : RelCtx} {Γ Γ' : Cedent} {A C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hΓ' : IsClosedCedent Γ')
    (hA : A.IsClosed) (hC : C.IsClosed)
    (hconnΓ : ∀ lf ∈ Γ, Connected R u lf.world) (hconnΓ' : ∀ lf ∈ Γ', Connected R u lf.world)
    (huv : Connected R u v) (huw : Connected R u w)
    (hprem1 : IKt2Provable (ifm u R Γ v A))
    (hprem2 : IKt2Provable (ifm u R (⟨v, A⟩ ::ₘ Γ') w C)) :
    IKt2Provable (ifm u R (Γ + Γ') w C) :=
  .mp (.mp (sound_cut_imp hR hΓ hΓ' hA hC hconnΓ hconnΓ' huv huw) hprem1) hprem2

/-! ### Soundness of Interpretation and Axiomatic Soundness for `ℓIKt2` -/

/-- Helper extracting `u ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent {lf}` when `u` is
in `R` or `u = lf.world`. -/
private theorem isPolytreeSeq_connected_of_mem {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    {u : WorldSym} (hu : u ∈ worldSymsRel R ∨ u = lf.world) :
    u ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent {lf} := by
  simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
  rcases hu with huR | rfl
  · exact Or.inl (Or.inl huR)
  · exact Or.inr rfl

/-- Lemma `lem:sequent-soundness-intuitionistic` (`labelled-proofs-axiomat.tex` L826) on tree-like
derivations `TreeLabIKt2`. -/
theorem treeLabIKt2_ifm_sound {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : TreeLabIKt2 cut R Γ lf) :
    ∀ u : WorldSym, u ∈ worldSymsRel R ∨ u = lf.world →
      IKt2Provable (ifm u R Γ lf.world lf.formula) := by
  induction h with
  | @id R₀ v A hA hpoly =>
    intro u hu
    have huv : Connected R₀ u v := hpoly.2 u (isPolytreeSeq_connected_of_mem hu) v
      (by simp [worldSymsCedent_singleton])
    exact sound_id hpoly.1 hA huv
  | @cut R₀ Γ₁ Γ₂ v A lf _ hpoly h1 h2 ih1 ih2 =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := Γ₁ + Γ₂) (lf := lf) hu
    have hΓ₁ := h1.toLabIKt2.isClosed_left
    have hA := h1.toLabIKt2.isClosed_right
    have hΓ₂ : IsClosedCedent Γ₂ := (@isClosedCedent_cons ⟨v, A⟩ Γ₂).mp h2.toLabIKt2.isClosed_left
      |>.2
    have hC := h2.toLabIKt2.isClosed_right
    have hp1 := h1.isPolytreeSeq
    have hp2 := h2.isPolytreeSeq
    have huv : Connected R₀ u v := by
      rcases hu with huR | rfl
      · exact hp1.2 u (Finset.mem_union_left _ (Finset.mem_union_left _ huR)) v
          (by simp [worldSymsCedent_singleton])
      · by_cases hR0 : R₀ = ∅
        · have hv_mem : v ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, A⟩ ::ₘ Γ₂) ∪
              worldSymsCedent {lf} := by simp [worldSymsCedent_cons]
          have hlf_mem : lf.world ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, A⟩ ::ₘ Γ₂) ∪
              worldSymsCedent {lf} := by simp [worldSymsCedent_singleton]
          exact hp2.2 lf.world hlf_mem v hv_mem
        · rcases Finset.nonempty_iff_ne_empty.mpr hR0 with ⟨a, ha⟩
          have h1c := hpoly.2 lf.world huin a.src
            (Finset.mem_union_left _ (Finset.mem_union_left _ (src_mem_worldSymsRel ha)))
          have h2c := hp1.2 a.src
            (Finset.mem_union_left _ (Finset.mem_union_left _ (src_mem_worldSymsRel ha))) v
            (by simp [worldSymsCedent_singleton])
          exact h1c.trans h2c
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    have hu_p1 : u ∈ worldSymsRel R₀ ∨ u = v := by
      rcases hu with huR | rfl
      · exact Or.inl huR
      · by_cases hvR : v ∈ worldSymsRel R₀
        · have huR : lf.world ∈ worldSymsRel R₀ := by
            by_contra hnot
            rw [connected_not_mem_iff hnot] at huv
            exact hnot (huv ▸ hvR)
          exact Or.inl huR
        · exact Or.inr ((connected_not_mem_iff hvR).mp huv.symm).symm
    have hconn1 : ∀ x ∈ Γ₁, Connected R₀ u x.world := fun x hx =>
      hpoly.2 u huin x.world (Finset.mem_union_left _ (Finset.mem_union_right _
        (by rw [worldSymsCedent_add]; exact Finset.mem_union_left _
              (world_mem_worldSymsCedent hx))))
    have hconn2 : ∀ x ∈ Γ₂, Connected R₀ u x.world := fun x hx =>
      hpoly.2 u huin x.world (Finset.mem_union_left _ (Finset.mem_union_right _
        (by rw [worldSymsCedent_add]; exact Finset.mem_union_right _
              (world_mem_worldSymsCedent hx))))
    exact sound_cut hpoly.1 hΓ₁ hΓ₂ hA hC hconn1 hconn2 huv huw (ih1 u hu_p1) (ih2 u hu)
  | @wkL R₀ Γ₀ v A lf hA hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := ⟨v, A⟩ ::ₘ Γ₀) (lf := lf) hu
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact sound_weak hpoly.1 h1.toLabIKt2.isClosed_left hA h1.toLabIKt2.isClosed_right huv huw
      (ih u hu)
  | @cntrL R₀ Γ₀ v A lf hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := ⟨v, A⟩ ::ₘ Γ₀) (lf := lf) hu
    have hcl := h1.toLabIKt2.isClosed_left
    have hA : A.IsClosed := ((@isClosedCedent_cons ⟨v, A⟩ _).mp hcl).1
    have hΓ₀ : IsClosedCedent Γ₀ :=
      ((@isClosedCedent_cons ⟨v, A⟩ Γ₀).mp ((@isClosedCedent_cons ⟨v, A⟩ _).mp hcl).2).2
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact sound_cntr hpoly.1 hΓ₀ hA h1.toLabIKt2.isClosed_right huv huw (ih u hu)
  | @impL R₀ Γ₁ Γ₂ v A B lf hpoly h1 h2 ih1 ih2 =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := ⟨v, .imp A B⟩ ::ₘ (Γ₁ + Γ₂)) (lf := lf) hu
    have hΓ₁ := h1.toLabIKt2.isClosed_left
    have hA := h1.toLabIKt2.isClosed_right
    have hB := ((@isClosedCedent_cons ⟨v, B⟩ Γ₂).mp h2.toLabIKt2.isClosed_left).1
    have hΓ₂ := ((@isClosedCedent_cons ⟨v, B⟩ Γ₂).mp h2.toLabIKt2.isClosed_left).2
    have hC := h2.toLabIKt2.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    have hu_p1 : u ∈ worldSymsRel R₀ ∨ u = v := by
      rcases hu with huR | rfl
      · exact Or.inl huR
      · by_cases hvR : v ∈ worldSymsRel R₀
        · have huR : lf.world ∈ worldSymsRel R₀ := by
            by_contra hnot
            rw [connected_not_mem_iff hnot] at huv
            exact hnot (huv ▸ hvR)
          exact Or.inl huR
        · exact Or.inr ((connected_not_mem_iff hvR).mp huv.symm).symm
    have hconn1 : ∀ x ∈ Γ₁, Connected R₀ u x.world := fun x hx =>
      hpoly.2 u huin x.world (Finset.mem_union_left _ (Finset.mem_union_right _
        (by rw [worldSymsCedent_cons, worldSymsCedent_add]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (world_mem_worldSymsCedent hx)))))
    have hconn2 : ∀ x ∈ Γ₂, Connected R₀ u x.world := fun x hx =>
      hpoly.2 u huin x.world (Finset.mem_union_left _ (Finset.mem_union_right _
        (by rw [worldSymsCedent_cons, worldSymsCedent_add]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (world_mem_worldSymsCedent hx)))))
    exact sound_impl hpoly.1 hΓ₁ hΓ₂ hA hB hC hconn1 hconn2 huv huw (ih1 u hu_p1) (ih2 u hu)
  | @impR R₀ Γ₀ v A B hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := Γ₀) (lf := ⟨v, .imp A B⟩) hu
    have hA := ((@isClosedCedent_cons ⟨v, A⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).1
    have hΓ₀ := ((@isClosedCedent_cons ⟨v, A⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).2
    have hB := h1.toLabIKt2.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    exact sound_impr hpoly.1 hΓ₀ hA hB huv (ih u hu)
  | @allL R₀ Γ₀ v A C lf hA hC hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := ⟨v, .all A⟩ ::ₘ Γ₀) (lf := lf) hu
    have hΓ₀ := ((@isClosedCedent_cons ⟨v, A.subst0 C⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).2
    have hD := h1.toLabIKt2.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact sound_fal hpoly.1 hΓ₀ hA hC hD huv huw (ih u hu)
  | @allR R₀ Γ₀ v A P hA hPΓ hPA hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := Γ₀) (lf := ⟨v, .all A⟩) hu
    have hΓ₀ := h1.toLabIKt2.isClosed_left
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    exact sound_far hpoly.1 hΓ₀ hA hPΓ hPA huv (ih u hu)
  | @boxL R₀ Γ₀ v w A lf hvw hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := ⟨v, .box A⟩ ::ₘ Γ₀) (lf := lf) hu
    have hA := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).1
    have hΓ₀ := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).2
    have hC := h1.toLabIKt2.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have hux : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact sound_boxl hpoly.1 hΓ₀ hA hC hvw huv hux (ih u hu)
  | @boxR R₀ Γ₀ v w A hwR hwΓ _ hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := Γ₀) (lf := ⟨v, .box A⟩) hu
    have hΓ₀ := h1.toLabIKt2.isClosed_left
    have hA := h1.toLabIKt2.isClosed_right
    have hR' := h1.isPolytreeSeq.1
    have hv_conn : ∀ z ∈ worldSymsRel R₀, Connected R₀ z v := fun z hz =>
      hpoly.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)) v
        (by simp [worldSymsCedent_singleton])
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    have hu' : u ∈ worldSymsRel (insert ⟨v, w⟩ R₀) ∨ u = w := by
      rcases hu with huR | rfl
      · exact Or.inl (worldSymsRel_mono (Finset.subset_insert _ _) huR)
      · exact Or.inl (src_mem_worldSymsRel (Finset.mem_insert_self _ _))
    exact sound_boxr hpoly.1 hR' hΓ₀ hA hwR hwΓ hv_conn huv (ih u hu')
  | @bboxL R₀ Γ₀ w v A lf hwv hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := ⟨v, .bbox A⟩ ::ₘ Γ₀) (lf := lf) hu
    have hA := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).1
    have hΓ₀ := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2.isClosed_left).2
    have hC := h1.toLabIKt2.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have hux : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact sound_bboxl hpoly.1 hΓ₀ hA hC hwv huv hux (ih u hu)
  | @bboxR R₀ Γ₀ w v A hwR hwΓ _ hpoly h1 ih =>
    intro u hu
    have huin := isPolytreeSeq_connected_of_mem (Γ := Γ₀) (lf := ⟨v, .bbox A⟩) hu
    have hΓ₀ := h1.toLabIKt2.isClosed_left
    have hA := h1.toLabIKt2.isClosed_right
    have hR' := h1.isPolytreeSeq.1
    have hv_conn : ∀ z ∈ worldSymsRel R₀, Connected R₀ z v := fun z hz =>
      hpoly.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)) v
        (by simp [worldSymsCedent_singleton])
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    have hu' : u ∈ worldSymsRel (insert ⟨w, v⟩ R₀) ∨ u = w := by
      rcases hu with huR | rfl
      · exact Or.inl (worldSymsRel_mono (Finset.subset_insert _ _) huR)
      · exact Or.inl (dst_mem_worldSymsRel (Finset.mem_insert_self _ _))
    exact sound_bboxr hpoly.1 hR' hΓ₀ hA hwR hwΓ hv_conn huv (ih u hu')

/-- Lemma `lem:sequent-soundness-intuitionistic` (`labelled-proofs-axiomat.tex` L826): any
polytree sequent provable in `ℓIKt2` has its intuitionistic formula interpretation provable in
`IKt2` at every world `u` occurring in `R` or `u = w`. -/
theorem labIKt2_ifm_sound {cut : Bool} {R : RelCtx} {Γ : Cedent} {w : WorldSym} {A : Formula}
    (hpoly : IsPolytreeSeq R Γ {⟨w, A⟩}) (h : LabIKt2 cut R Γ ⟨w, A⟩)
    {u : WorldSym} (hu : u ∈ worldSymsRel R ∨ u = w) :
    IKt2Provable (ifm u R Γ w A) :=
  treeLabIKt2_ifm_sound (labIKt2_tree_like hpoly h) u hu

/-- Theorem `prop:axiomsoundness`, item 1 (`labelled-proofs-axiomat.tex` L13): if `ℓIKt2 ⊢ A`
(with or without cut), then `IKt2 ⊢ A`. -/
theorem labIKt2_axiomatic_soundness {cut : Bool} {A : Formula}
    (h : LabIKt2.ProvableFormula cut A) : IKt2Provable A := by
  have hpoly : IsPolytreeSeq (∅ : RelCtx) (0 : Cedent) {⟨0, A⟩} := by
    refine ⟨⟨by simp, by simp, by simp, by simp [worldSymsRel_empty]⟩, ?_⟩
    intro u hu v hv
    simp only [worldSymsRel_empty, worldSymsCedent_zero, worldSymsCedent_singleton,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hu hv
    subst hu; subst hv; exact Connected.refl _ _
  have hifm := labIKt2_ifm_sound hpoly h (u := 0) (Or.inr rfl)
  rw [ifm_self] at hifm
  have hT := ikt2_lfm_empty_fresh (w := 0) (Γ := (0 : Cedent))
    (by rw [worldSymsCedent_zero]; exact Finset.notMem_empty _)
  exact ikt2_top_imp_elim (.mp (ikt2_iff_mp
    (ikt2_iff_imp_congr hT (ikt2_iff_refl h.isClosed_right))) hifm)

end

end Papers.arxiv_2602_06253
