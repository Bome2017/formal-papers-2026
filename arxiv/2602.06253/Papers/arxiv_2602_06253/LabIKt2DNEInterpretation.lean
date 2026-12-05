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

public import Papers.arxiv_2602_06253.IntuitionisticAxiomaticSoundness

/-!
# Polytree Formula Interpretation for `LabIKt2DNE`

Supporting machinery for Section 7.5 of `arXiv:2602.06253v1`:
- right-cedent negation `negCedent` and its world/symbol/closedness/renaming invariants;
- tree-like derivations `TreeLabIKt2DNE` and `labIKt2DNE_tree_like`;
- `Kt2` local soundness of `∀_r` (`sound_far_kt2`) and `(¬¬)` (`sound_dne_kt2`);
- `Kt2` soundness of the intuitionistic formula interpretation `ifm` on `LabIKt2DNE`
  polytree sequents (`treeLabIKt2DNE_ifm_sound`, `labIKt2DNE_ifm_sound`).
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Negated Right Cedents -/

/-- Negate every formula in a cedent (`¬Δ`, footnote to `lem:lIKtSO+negneg`). -/
@[expose] public def negCedent (Δ : Cedent) : Cedent :=
  Δ.map fun lf => ⟨lf.world, lf.formula.neg⟩

@[simp] theorem negCedent_zero : negCedent 0 = 0 := by
  simp [negCedent]

@[simp] theorem negCedent_singleton (lf : LabFormula) :
    negCedent {lf} = {⟨lf.world, lf.formula.neg⟩} := by
  simp [negCedent]

@[simp] theorem negCedent_cons (lf : LabFormula) (Δ : Cedent) :
    negCedent (lf ::ₘ Δ) = ⟨lf.world, lf.formula.neg⟩ ::ₘ negCedent Δ := by
  simp [negCedent]

@[simp] theorem negCedent_add (Δ₁ Δ₂ : Cedent) :
    negCedent (Δ₁ + Δ₂) = negCedent Δ₁ + negCedent Δ₂ := by
  simp [negCedent]

@[simp] theorem mem_negCedent {lf : LabFormula} {Δ : Cedent} :
    lf ∈ negCedent Δ ↔ ∃ lf₀ ∈ Δ, lf = ⟨lf₀.world, lf₀.formula.neg⟩ := by
  simp only [negCedent, Multiset.mem_map, eq_comm]

@[simp] theorem worldSymsCedent_negCedent (Δ : Cedent) :
    worldSymsCedent (negCedent Δ) = worldSymsCedent Δ := by
  ext w
  simp only [mem_worldSymsCedent, mem_negCedent]
  constructor
  · rintro ⟨_, ⟨lf₀, hlf₀, rfl⟩, rfl⟩; exact ⟨lf₀, hlf₀, rfl⟩
  · rintro ⟨lf₀, hlf₀, rfl⟩; exact ⟨_, ⟨lf₀, hlf₀, rfl⟩, rfl⟩

@[simp] theorem propSymsCedent_negCedent (Δ : Cedent) :
    propSymsCedent (negCedent Δ) = propSymsCedent Δ := by
  ext P
  simp only [mem_propSymsCedent, mem_negCedent]
  constructor
  · rintro ⟨_, ⟨lf₀, hlf₀, rfl⟩, hP⟩; exact ⟨lf₀, hlf₀, by simpa using hP⟩
  · rintro ⟨lf₀, hlf₀, hP⟩; exact ⟨_, ⟨lf₀, hlf₀, rfl⟩, by simpa using hP⟩

@[simp] theorem isClosedCedent_negCedent {Δ : Cedent} :
    IsClosedCedent (negCedent Δ) ↔ IsClosedCedent Δ := by
  constructor
  · intro h lf hlf
    exact (h ⟨lf.world, lf.formula.neg⟩ (mem_negCedent.mpr ⟨lf, hlf, rfl⟩)).1
  · intro h lf hlf
    rcases mem_negCedent.mp hlf with ⟨lf₀, hlf₀, rfl⟩
    exact Formula.isClosed_neg (h lf₀ hlf₀)

@[simp] theorem renameWorldCedent_negCedent (f : WorldSym → WorldSym) (Δ : Cedent) :
    renameWorldCedent f (negCedent Δ) = negCedent (renameWorldCedent f Δ) := by
  induction Δ using Multiset.induction_on with
  | empty => simp [negCedent_zero, renameWorldCedent_zero]
  | cons lf Δ ih =>
    rw [negCedent_cons, renameWorldCedent_cons, LabFormula.renameWorld_mk,
      renameWorldCedent_cons, negCedent_cons, LabFormula.renameWorld_mk, ih]

/-! ### Tree-Like Derivations for `LabIKt2DNE` -/

/-- Tree-like single-succedent `ℓIKt2 + (¬¬)` calculus where every node is a polytree sequent. -/
inductive TreeLabIKt2DNE : RelCtx → Cedent → LabFormula → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → IsPolytreeSeq R {⟨v, A⟩} {⟨v, A⟩} → TreeLabIKt2DNE R {⟨v, A⟩} ⟨v, A⟩
  | cut {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      IsPolytreeSeq R (Γ + Γ') {lf} →
      TreeLabIKt2DNE R Γ ⟨v, A⟩ → TreeLabIKt2DNE R (⟨v, A⟩ ::ₘ Γ') lf →
      TreeLabIKt2DNE R (Γ + Γ') lf
  | wkL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      A.IsClosed → IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2DNE R Γ lf → TreeLabIKt2DNE R (⟨v, A⟩ ::ₘ Γ) lf
  | cntrL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      IsPolytreeSeq R (⟨v, A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2DNE R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) lf → TreeLabIKt2DNE R (⟨v, A⟩ ::ₘ Γ) lf
  | impL {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A B : Formula} {lf : LabFormula} :
      IsPolytreeSeq R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) {lf} →
      TreeLabIKt2DNE R Γ ⟨v, A⟩ → TreeLabIKt2DNE R (⟨v, B⟩ ::ₘ Γ') lf →
      TreeLabIKt2DNE R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) lf
  | impR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A B : Formula} :
      IsPolytreeSeq R Γ {⟨v, .imp A B⟩} →
      TreeLabIKt2DNE R (⟨v, A⟩ ::ₘ Γ) ⟨v, B⟩ → TreeLabIKt2DNE R Γ ⟨v, .imp A B⟩
  | allL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A C : Formula} {lf : LabFormula} :
      A.ClosedAt 1 → C.IsClosed → IsPolytreeSeq R (⟨v, .all A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2DNE R (⟨v, A.subst0 C⟩ ::ₘ Γ) lf → TreeLabIKt2DNE R (⟨v, .all A⟩ ::ₘ Γ) lf
  | allR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ A.propSyms →
      IsPolytreeSeq R Γ {⟨v, .all A⟩} →
      TreeLabIKt2DNE R Γ ⟨v, A.subst0 (.prop P)⟩ → TreeLabIKt2DNE R Γ ⟨v, .all A⟩
  | boxL {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨v, w⟩ ∈ R → IsPolytreeSeq R (⟨v, .box A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2DNE R (⟨w, A⟩ ::ₘ Γ) lf → TreeLabIKt2DNE R (⟨v, .box A⟩ ::ₘ Γ) lf
  | boxR {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ≠ v →
      IsPolytreeSeq R Γ {⟨v, .box A⟩} →
      TreeLabIKt2DNE (insert ⟨v, w⟩ R) Γ ⟨w, A⟩ → TreeLabIKt2DNE R Γ ⟨v, .box A⟩
  | bboxL {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨u, v⟩ ∈ R → IsPolytreeSeq R (⟨v, .bbox A⟩ ::ₘ Γ) {lf} →
      TreeLabIKt2DNE R (⟨u, A⟩ ::ₘ Γ) lf → TreeLabIKt2DNE R (⟨v, .bbox A⟩ ::ₘ Γ) lf
  | bboxR {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ≠ v →
      IsPolytreeSeq R Γ {⟨v, .bbox A⟩} →
      TreeLabIKt2DNE (insert ⟨u, v⟩ R) Γ ⟨u, A⟩ → TreeLabIKt2DNE R Γ ⟨v, .bbox A⟩
  | dne {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → IsPolytreeSeq R Γ {⟨v, A⟩} →
      TreeLabIKt2DNE R Γ ⟨v, A.neg.neg⟩ → TreeLabIKt2DNE R Γ ⟨v, A⟩

theorem TreeLabIKt2DNE.toLabIKt2DNE {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : TreeLabIKt2DNE R Γ lf) : LabIKt2DNE R Γ lf := by
  induction h with
  | id hA _ => exact .id hA
  | cut _ _ _ ih1 ih2 => exact .cut ih1 ih2
  | wkL hA _ _ ih => exact .wkL hA ih
  | cntrL _ _ ih => exact .cntrL ih
  | impL _ _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ _ ih => exact .impR ih
  | allL hA hC _ _ ih => exact .allL hA hC ih
  | allR hA hΓ hA' _ _ ih => exact .allR hA hΓ hA' ih
  | boxL hr _ _ ih => exact .boxL hr ih
  | boxR hR hΓ hv _ _ ih => exact .boxR hR hΓ hv ih
  | bboxL hr _ _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hv _ _ ih => exact .bboxR hR hΓ hv ih
  | dne hA _ _ ih => exact .dne hA ih

theorem TreeLabIKt2DNE.isPolytreeSeq {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : TreeLabIKt2DNE R Γ lf) : IsPolytreeSeq R Γ {lf} := by
  cases h with
  | id _ hp | cut hp _ _ | wkL _ hp _ | cntrL hp _ | impL hp _ _ | impR hp _
  | allL _ _ hp _ | allR _ _ _ hp _ | boxL _ hp _ | boxR _ _ _ hp _
  | bboxL _ hp _ | bboxR _ _ _ hp _ | dne _ hp _ => exact hp

private theorem isPolytreeSeq_subset {R : RelCtx} {Γ Γ' Δ Δ' : Cedent}
    (h : IsPolytreeSeq R Γ Δ)
    (hsub : worldSymsRel R ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ' ⊆
      worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ) : IsPolytreeSeq R Γ' Δ' :=
  ⟨h.1, fun _ hu _ hv => h.2 _ (hsub hu) _ (hsub hv)⟩

private theorem rename_cons_lab (f : WorldSym → WorldSym) (v : WorldSym) (A : Formula)
    (Γ : Cedent) : renameWorldCedent f (⟨v, A⟩ ::ₘ Γ) = ⟨f v, A⟩ ::ₘ renameWorldCedent f Γ := by
  rw [renameWorldCedent_cons, LabFormula.renameWorld_mk]

private theorem exists_cut_world_witness {R : RelCtx} {Γ₁ Γ₂ Δ : Cedent}
    (f : WorldSym → WorldSym) (v : WorldSym) :
    ∃ g : WorldSym → WorldSym,
      renameWorldRel g R = renameWorldRel f R ∧
      renameWorldCedent g Γ₁ = renameWorldCedent f Γ₁ ∧
      renameWorldCedent g Γ₂ = renameWorldCedent f Γ₂ ∧
      renameWorldCedent g Δ = renameWorldCedent f Δ ∧
      (let S := worldSymsRel (renameWorldRel f R) ∪
         worldSymsCedent (renameWorldCedent f Γ₁ + renameWorldCedent f Γ₂) ∪
         worldSymsCedent (renameWorldCedent f Δ)
       g v ∈ S ∨ S = ∅) := by
  let S := worldSymsRel (renameWorldRel f R) ∪
    worldSymsCedent (renameWorldCedent f Γ₁ + renameWorldCedent f Γ₂) ∪
    worldSymsCedent (renameWorldCedent f Δ)
  by_cases hmem : f v ∈ S
  · exact ⟨f, rfl, rfl, rfl, rfl, Or.inl hmem⟩
  · rcases Finset.eq_empty_or_nonempty S with hS | ⟨u₀, hu₀⟩
    · exact ⟨f, rfl, rfl, rfl, rfl, Or.inr hS⟩
    · have hwR : ∀ w ∈ worldSymsRel R, f w ∈ S := fun w hw => by
        simp only [S, Finset.mem_union]
        left; left
        rcases mem_worldSymsRel.mp hw with ⟨b, hb, rfl | rfl⟩
        · exact src_mem_worldSymsRel (renameWorldRel_mem hb)
        · exact dst_mem_worldSymsRel (renameWorldRel_mem hb)
      have hwC : ∀ Θ : Cedent, ∀ w ∈ worldSymsCedent Θ,
          f w ∈ worldSymsCedent (renameWorldCedent f Θ) := fun Θ w hw => by
        rcases mem_worldSymsCedent.mp hw with ⟨lf, hlf, rfl⟩
        exact world_mem_worldSymsCedent (mem_renameWorldCedent.mpr ⟨lf, hlf, rfl⟩)
      have rC : ∀ Θ, f v ∉ worldSymsCedent (renameWorldCedent f Θ) →
          renameWorldCedent (fun x => if f x = f v then u₀ else f x) Θ =
            renameWorldCedent f Θ := fun Θ h =>
        renameWorldCedent_congr fun w hw => ite_eq_right_iff.mpr fun hfv =>
          absurd (hfv ▸ hwC Θ w hw) h
      refine ⟨fun x => if f x = f v then u₀ else f x,
        renameWorldRel_congr fun w hw => ite_eq_right_iff.mpr fun hfv =>
          absurd (hfv ▸ hwR w hw) hmem,
        rC _ (fun h => hmem (by simp [S, worldSymsCedent_add, h])),
        rC _ (fun h => hmem (by simp [S, worldSymsCedent_add, h])),
        rC _ (fun h => hmem (by simp [S, h])),
        Or.inl (by dsimp only; simp only [↓reduceIte]; exact hu₀)⟩

private theorem isPolytreeSeq_cut_insert {R : RelCtx} {Γ Δ : Cedent} (u₀ : WorldSym)
    (hpoly : IsPolytreeSeq R Γ Δ)
    (hu₀ : u₀ ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ ∨
      worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ = ∅)
    {Γ' Δ' : Cedent} (hΓ' : worldSymsCedent Γ' ⊆ insert u₀ (worldSymsCedent Γ))
    (hΔ' : worldSymsCedent Δ' ⊆ insert u₀ (worldSymsCedent Δ)) : IsPolytreeSeq R Γ' Δ' := by
  refine ⟨hpoly.1, fun u hu v hv => ?_⟩
  rcases hu₀ with hu₀ | hE
  · have sub : ∀ z ∈ worldSymsRel R ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ',
        z ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent Δ := fun z hz => by
      simp only [Finset.mem_union] at hz hu₀ ⊢
      rcases hz with (h | h) | h
      · exact Or.inl (Or.inl h)
      · rcases Finset.mem_insert.mp (hΓ' h) with rfl | h' <;> [exact hu₀; exact Or.inl (Or.inr h')]
      · rcases Finset.mem_insert.mp (hΔ' h) with rfl | h' <;> [exact hu₀; exact Or.inr h']
    exact hpoly.2 u (sub u hu) v (sub v hv)
  · have eq0 : ∀ z ∈ worldSymsRel R ∪ worldSymsCedent Γ' ∪ worldSymsCedent Δ', z = u₀ :=
      fun z hz => by
        have hn := Finset.eq_empty_iff_forall_notMem.mp hE z
        simp only [Finset.mem_union, not_or] at hn hz
        rcases hz with (h | h) | h
        · exact absurd h hn.1.1
        · exact (Finset.mem_insert.mp (hΓ' h)).elim id fun h' => absurd h' hn.1.2
        · exact (Finset.mem_insert.mp (hΔ' h)).elim id fun h' => absurd h' hn.2
    rw [eq0 u hu, eq0 v hv]; exact Connected.refl R u₀

private theorem isPolytreeRel_fresh_edge_dne {R : RelCtx} {x y : WorldSym} {a : RelAtom}
    (ha : a = ⟨x, y⟩ ∨ a = ⟨y, x⟩) (hR : IsPolytreeRel R) (hxy : x ≠ y)
    (hyR : y ∉ worldSymsRel R) (hxR : x ∈ worldSymsRel R ∨ R = ∅) :
    IsPolytreeRel (insert a R) := by
  have ha_not : a ∉ R := fun hm => by
    rcases ha with rfl | rfl <;> [exact hyR (dst_mem_worldSymsRel hm);
      exact hyR (src_mem_worldSymsRel hm)]
  have ha_ne : a.src ≠ a.dst := by rcases ha with rfl | rfl <;> [exact hxy; exact hxy.symm]
  have hrev_not : ⟨a.dst, a.src⟩ ∉ R := fun hm => by
    rcases ha with rfl | rfl <;> [exact hyR (src_mem_worldSymsRel hm);
      exact hyR (dst_mem_worldSymsRel hm)]
  refine ⟨fun b hb => (Finset.mem_insert.mp hb).elim (fun h => h ▸ ha_ne) (hR.1 b),
    fun b hb hr => ?_, fun b hb hconn => ?_, fun u hu v hv => ?_⟩
  · rcases Finset.mem_insert.mp hr with hr_a | hr_R <;>
      rcases Finset.mem_insert.mp hb with rfl | hbR
    · exact ha_ne (congrArg RelAtom.src hr_a).symm
    · have hba : b = ⟨a.dst, a.src⟩ := by
        ext <;> [exact congrArg RelAtom.dst hr_a; exact congrArg RelAtom.src hr_a]
      exact hrev_not (hba ▸ hbR)
    · exact hrev_not hr_R
    · exact hR.2.1 b hbR hr_R
  · rcases Finset.mem_insert.mp hb with rfl | hbR
    · rw [Finset.erase_insert ha_not] at hconn
      rcases ha with rfl | rfl <;>
        [exact hxy ((connected_not_mem_iff hyR).mp hconn.symm).symm;
         exact hxy ((connected_not_mem_iff hyR).mp hconn).symm]
    · rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha_not hbR)] at hconn
      let f : WorldSym → WorldSym := fun z => if z = y then x else z
      have hmap := Connected.map f hconn
      have hf_src : f b.src = b.src :=
        ite_eq_right_iff.mpr fun h => absurd (h ▸ src_mem_worldSymsRel hbR) hyR
      have hf_dst : f b.dst = b.dst :=
        ite_eq_right_iff.mpr fun h => absurd (h ▸ dst_mem_worldSymsRel hbR) hyR
      have hf_erase : renameWorldRel f (R.erase b) = R.erase b := by
        rw [renameWorldRel_congr (f := f) (g := _root_.id) fun w hw =>
            ite_eq_right_iff.mpr fun (h : w = y) =>
              absurd (h ▸ worldSymsRel_mono (Finset.erase_subset b R) hw) hyR,
          renameWorldRel_id]
      have hf_a : a.renameWorld f = ⟨x, x⟩ := by
        have hfx : f x = x := ite_eq_right_iff.mpr fun h => absurd h hxy
        have hfy : f y = x := by simp [f]
        rcases ha with rfl | rfl <;> simp [hfx, hfy]
      have hdrop : ∀ p q, Connected (insert ⟨x, x⟩ (R.erase b)) p q →
          Connected (R.erase b) p q := fun p q h => by
        induction h with
        | rel _ _ hab =>
          rcases Finset.mem_insert.mp hab with hl | haR
          · cases hl; exact Connected.refl _ x
          · exact Connected.rel haR
        | refl a => exact Connected.refl _ a
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      rw [renameWorldRel_insert, hf_a, hf_erase, hf_src, hf_dst] at hmap
      exact hR.2.2.1 b hbR (hdrop _ _ hmap)
  · have hconn_ax : ∀ z ∈ worldSymsRel (insert a R), Connected (insert a R) z x := by
      intro z hz; rw [worldSymsRel_insert] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz
      have hxy_c : Connected (insert a R) x y := by
        rcases ha with rfl | rfl <;> [exact Connected.rel (Finset.mem_insert_self _ _);
          exact (Connected.rel (Finset.mem_insert_self _ _)).symm]
      rcases hz with hz_a | hzR
      · have hzx : z = x ∨ z = y := by rcases ha with rfl | rfl <;> [exact hz_a; exact hz_a.symm]
        exact hzx.elim (fun h => h ▸ Connected.refl _ _) fun h => h ▸ hxy_c.symm
      · rcases hxR with hx_mem | rfl
        · exact (hR.2.2.2 z hzR x hx_mem).mono (Finset.subset_insert a R)
        · simp at hzR
    exact (hconn_ax u hu).trans (hconn_ax v hv).symm

private theorem isPolytreeSeq_fresh_step {R : RelCtx} {Γ : Cedent} {v w : WorldSym}
    {a : RelAtom} (ha : a = ⟨v, w⟩ ∨ a = ⟨w, v⟩) {B C : Formula}
    (hseq : IsPolytreeSeq R Γ {⟨v, B⟩}) (hwR : w ∉ worldSymsRel R) (hwv : w ≠ v) :
    IsPolytreeSeq (insert a R) Γ {⟨w, C⟩} := by
  have hv_in : v ∈ worldSymsRel R ∪ worldSymsCedent Γ ∪ worldSymsCedent {⟨v, B⟩} :=
    Finset.mem_union_right _ (by simp [worldSymsCedent_singleton])
  have hvR : v ∈ worldSymsRel R ∨ R = ∅ := by
    by_cases hne : R = ∅
    · exact Or.inr hne
    · rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨b, hb⟩
      have hvb := hseq.2 v hv_in b.src (Finset.mem_union_left _ (Finset.mem_union_left _
        (src_mem_worldSymsRel hb)))
      by_cases hm : v ∈ worldSymsRel R
      · exact Or.inl hm
      · rw [connected_not_mem_iff hm] at hvb
        exact Or.inl (hvb ▸ src_mem_worldSymsRel hb)
  refine ⟨isPolytreeRel_fresh_edge_dne ha hseq.1 hwv.symm hwR hvR, ?_⟩
  have haw : Connected (insert a R) w v := by
    rcases ha with rfl | rfl <;> [exact (Connected.rel (Finset.mem_insert_self _ _)).symm;
      exact Connected.rel (Finset.mem_insert_self _ _)]
  have hc : ∀ z ∈ worldSymsRel (insert a R) ∪ worldSymsCedent Γ ∪ worldSymsCedent {⟨w, C⟩},
      Connected (insert a R) z v := fun z hz => by
    simp only [Finset.mem_union, worldSymsRel_insert, worldSymsCedent_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ((hz1 | hzR) | hzG) | rfl
    · rcases ha with rfl | rfl <;> rcases hz1 with rfl | rfl <;>
        [exact Connected.refl _ _; exact haw; exact haw; exact Connected.refl _ _]
    · exact (hseq.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hzR)) v hv_in).mono
        (Finset.subset_insert a R)
    · exact (hseq.2 z (Finset.mem_union_left _ (Finset.mem_union_right _ hzG)) v hv_in).mono
        (Finset.subset_insert a R)
    · exact haw
  exact fun u hu v' hv' => (hc u hu).trans (hc v' hv').symm

private theorem labIKt2DNE_tree_like_aux {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2DNE R Γ lf) :
    ∀ f : WorldSym → WorldSym,
      IsPolytreeSeq (renameWorldRel f R) (renameWorldCedent f Γ) {lf.renameWorld f} →
      TreeLabIKt2DNE (renameWorldRel f R) (renameWorldCedent f Γ) (lf.renameWorld f) := by
  intro f hpoly
  induction h generalizing f with
  | @id R₀ v A hA =>
    simp only [renameWorldCedent_singleton, LabFormula.renameWorld_mk] at hpoly ⊢
    exact .id hA hpoly
  | @cut R₀ Γ₁ Γ₂ v A lf₀ _ _ ih1 ih2 =>
    rw [renameWorldCedent_add] at hpoly ⊢
    rcases exists_cut_world_witness (R := R₀) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := {lf₀}) f v with
      ⟨g, hgR, hg1, hg2, hgD, hgv⟩
    simp only [renameWorldCedent_singleton] at hgD hgv
    have hgD' : lf₀.renameWorld g = lf₀.renameWorld f := by simpa using hgD
    have hp1 : IsPolytreeSeq (renameWorldRel f R₀) (renameWorldCedent f Γ₁) {⟨g v, A⟩} :=
      isPolytreeSeq_cut_insert (g v) hpoly hgv
        (by
          rw [worldSymsCedent_add]
          exact Finset.subset_union_left.trans (Finset.subset_insert _ _))
        (by rw [worldSymsCedent_singleton]; exact Finset.singleton_subset_iff.mpr (by simp))
    have hp2 : IsPolytreeSeq (renameWorldRel f R₀) (⟨g v, A⟩ ::ₘ renameWorldCedent f Γ₂)
        {lf₀.renameWorld f} := isPolytreeSeq_cut_insert (g v) hpoly hgv
      (by rw [worldSymsCedent_cons, worldSymsCedent_add]
          exact Finset.insert_subset_insert _ Finset.subset_union_right) (Finset.subset_insert _ _)
    have d1 := ih1 g (by rw [hgR, hg1, LabFormula.renameWorld_mk]; exact hp1)
    have d2 := ih2 g (by rw [hgR, rename_cons_lab, hg2, hgD']; exact hp2)
    rw [hgR, hg1, LabFormula.renameWorld_mk] at d1; rw [hgR, rename_cons_lab, hg2, hgD'] at d2
    exact .cut hpoly d1 d2
  | wkL hA _ ih =>
    rw [rename_cons_lab] at hpoly ⊢
    exact .wkL hA hpoly (ih f (isPolytreeSeq_subset hpoly fun _ hz => by
      simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢; tauto))
  | cntrL _ ih =>
    rw [rename_cons_lab] at hpoly ⊢
    have d := ih f (by rw [rename_cons_lab, rename_cons_lab]
                       exact isPolytreeSeq_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_lab, rename_cons_lab] at d; exact .cntrL hpoly d
  | @impL R₀ Γ₁ Γ₂ v A B lf₀ _ _ ih1 ih2 =>
    rw [rename_cons_lab, renameWorldCedent_add] at hpoly ⊢
    have d1 := ih1 f (by
      rw [LabFormula.renameWorld_mk]
      exact isPolytreeSeq_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          worldSymsCedent_singleton, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    have d2 := ih2 f (by
      rw [rename_cons_lab]
      exact isPolytreeSeq_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_add,
          Finset.mem_insert] at hz ⊢; tauto)
    rw [LabFormula.renameWorld_mk] at d1; rw [rename_cons_lab] at d2; exact .impL hpoly d1 d2
  | @impR R₀ Γ₀ v A B _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    have d := ih f (by
      rw [rename_cons_lab, LabFormula.renameWorld_mk]
      exact isPolytreeSeq_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, worldSymsCedent_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    rw [rename_cons_lab, LabFormula.renameWorld_mk] at d; exact .impR hpoly d
  | @allL R₀ Γ₀ v A C lf₀ hA hC _ ih =>
    rw [rename_cons_lab] at hpoly ⊢
    have d := ih f (by rw [rename_cons_lab]
                       exact isPolytreeSeq_subset hpoly (by simp [worldSymsCedent_cons]))
    rw [rename_cons_lab] at d; exact .allL hA hC hpoly d
  | @allR R₀ Γ₀ v A P hA hPΓ hPA _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    have d := ih f (by rw [LabFormula.renameWorld_mk]
                       exact isPolytreeSeq_subset hpoly (by simp [worldSymsCedent_singleton]))
    rw [LabFormula.renameWorld_mk] at d
    exact .allR hA (by simpa [propSymsCedent_renameWorldCedent] using hPΓ) hPA hpoly d
  | @boxL R₀ Γ₀ v w A lf₀ hr _ ih =>
    rw [rename_cons_lab] at hpoly ⊢
    have hr' := renameWorldRel_mem (f := f) hr
    have d := ih f (by
      rw [rename_cons_lab]
      exact isPolytreeSeq_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢
        rcases hz with (h1 | (rfl | h2)) | h3
        · tauto
        · exact Or.inl (Or.inl (dst_mem_worldSymsRel hr'))
        · tauto
        · tauto)
    rw [rename_cons_lab] at d; exact .boxL hr' hpoly d
  | @boxR R₀ Γ₀ v w A hwR hwΓ hwv _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    let S := worldSymsRel (renameWorldRel f R₀) ∪
      worldSymsCedent (renameWorldCedent f Γ₀) ∪ {f v}
    let w' := Formula.freshNat S
    have hS := Formula.freshNat_not_mem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hS
    let f' : WorldSym → WorldSym := fun x => if x = w then w' else f x
    have hf'R : renameWorldRel f' R₀ = renameWorldRel f R₀ :=
      renameWorldRel_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hwR
    have hf'Γ : renameWorldCedent f' Γ₀ = renameWorldCedent f Γ₀ :=
      renameWorldCedent_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) hwΓ
    have hf'v : f' v = f v := ite_eq_right_iff.mpr fun h => absurd h hwv.symm
    have hf'w : f' w = w' := by simp [f']
    have hf'ins :
        renameWorldRel f' (insert ⟨v, w⟩ R₀) = insert ⟨f v, w'⟩ (renameWorldRel f R₀) := by
      rw [renameWorldRel_insert, RelAtom.renameWorld_mk, hf'R, hf'v, hf'w]
    have d := ih f' (by
      rw [hf'ins, hf'Γ, LabFormula.renameWorld_mk, hf'w]
      exact isPolytreeSeq_fresh_step (a := ⟨f v, w'⟩) (Or.inl rfl) hpoly hS.1.1 hS.2)
    rw [hf'ins, hf'Γ, LabFormula.renameWorld_mk, hf'w] at d
    exact .boxR hS.1.1 hS.1.2 hS.2 hpoly d
  | @bboxL R₀ Γ₀ u v A lf₀ hr _ ih =>
    rw [rename_cons_lab] at hpoly ⊢
    have hr' := renameWorldRel_mem (f := f) hr
    have d := ih f (by
      rw [rename_cons_lab]
      exact isPolytreeSeq_subset hpoly fun _ hz => by
        simp only [Finset.mem_union, worldSymsCedent_cons, Finset.mem_insert] at hz ⊢
        rcases hz with (h1 | (rfl | h2)) | h3
        · tauto
        · exact Or.inl (Or.inl (src_mem_worldSymsRel hr'))
        · tauto
        · tauto)
    rw [rename_cons_lab] at d; exact .bboxL hr' hpoly d
  | @bboxR R₀ Γ₀ u v A huR huΓ huv _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    let S := worldSymsRel (renameWorldRel f R₀) ∪
      worldSymsCedent (renameWorldCedent f Γ₀) ∪ {f v}
    let u' := Formula.freshNat S
    have hS := Formula.freshNat_not_mem S
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hS
    let f' : WorldSym → WorldSym := fun x => if x = u then u' else f x
    have hf'R : renameWorldRel f' R₀ = renameWorldRel f R₀ :=
      renameWorldRel_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) huR
    have hf'Γ : renameWorldCedent f' Γ₀ = renameWorldCedent f Γ₀ :=
      renameWorldCedent_congr fun _ hx => ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) huΓ
    have hf'v : f' v = f v := ite_eq_right_iff.mpr fun h => absurd h huv.symm
    have hf'u : f' u = u' := by simp [f']
    have hf'ins :
        renameWorldRel f' (insert ⟨u, v⟩ R₀) = insert ⟨u', f v⟩ (renameWorldRel f R₀) := by
      rw [renameWorldRel_insert, RelAtom.renameWorld_mk, hf'R, hf'v, hf'u]
    have d := ih f' (by
      rw [hf'ins, hf'Γ, LabFormula.renameWorld_mk, hf'u]
      exact isPolytreeSeq_fresh_step (a := ⟨u', f v⟩) (Or.inr rfl) hpoly hS.1.1 hS.2)
    rw [hf'ins, hf'Γ, LabFormula.renameWorld_mk, hf'u] at d
    exact .bboxR hS.1.1 hS.1.2 hS.2 hpoly d
  | @dne R₀ Γ₀ v A hA _ ih =>
    rw [LabFormula.renameWorld_mk] at hpoly ⊢
    have d := ih f (by
      rw [LabFormula.renameWorld_mk]
      exact isPolytreeSeq_subset hpoly (by simp [worldSymsCedent_singleton]))
    rw [LabFormula.renameWorld_mk] at d
    exact .dne hA hpoly d

/-- Any polytree sequent derivable in `LabIKt2DNE` admits a tree-like derivation
`TreeLabIKt2DNE`. -/
theorem labIKt2DNE_tree_like {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (hpoly : IsPolytreeSeq R Γ {lf}) (h : LabIKt2DNE R Γ lf) : TreeLabIKt2DNE R Γ lf := by
  simpa using labIKt2DNE_tree_like_aux h _root_.id (by simpa using hpoly)

/-! ### `Kt2` Soundness of `ifm` for `LabIKt2DNE` -/

private theorem kt2_impCtx_map {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (h : Kt2Provable (A.imp B)) : Kt2Provable ((F.impPlug A).imp (F.impPlug B)) := by
  have ⟨hA, hB⟩ := kt2_isClosed h
  induction F with
  | hole => exact h
  | branch C F ih =>
    have h1 := ih hF.2
    have hFA := F.isClosed_impPlug hF.2 hA
    have hFB := F.isClosed_impPlug hF.2 hB
    exact .mp (.ofIKt2 (.axS hF.1 hFA hFB))
      (.mp (.ofIKt2 (.axK (Formula.isClosed_imp hFA hFB) hF.1)) h1)
  | fwd F ih =>
    exact .mp (.ofIKt2 (.axDBox (F.isClosed_impPlug hF hA) (F.isClosed_impPlug hF hB)))
      (.necBox (ih hF))
  | bwd F ih =>
    exact .mp (.ofIKt2 (.axDBBox (F.isClosed_impPlug hF hA) (F.isClosed_impPlug hF hB)))
      (.necBBox (ih hF))

/-- Local soundness of `∀_r` in `Kt2`. -/
theorem sound_far_kt2 {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula} {P : ℕ}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.ClosedAt 1)
    (hPΓ : P ∉ propSymsCedent Γ) (hPA : P ∉ A.propSyms) (huv : Connected R u v)
    (hprem : Kt2Provable (ifm u R Γ v (A.subst0 (.prop P)))) :
    Kt2Provable (ifm u R Γ v A.all) := by
  rcases fm_ctx hR hΓ huv with ⟨F, hFcl, hFps, _, hFifm, _⟩
  have hAP : (A.subst0 (.prop P)).IsClosed := Formula.isClosed_subst0 hA trivial
  have hprem' : Kt2Provable (F.impPlug (A.subst0 (.prop P))) :=
    .mp (.ofIKt2 (ikt2_iff_mp (hFifm (A.subst0 (.prop P)) hAP))) hprem
  have hsub : (F.impPlug A).subst0 (.prop P) = F.impPlug (A.subst0 (.prop P)) :=
    F.impPlug_subst0 hFcl A (.prop P)
  have hPF : P ∉ (F.impPlug A).propSyms := by
    rw [F.propSyms_impPlug]; simp only [Finset.mem_union, not_or]
    exact ⟨fun hm => hPΓ (hFps hm), hPA⟩
  have hgen : Kt2Provable (F.impPlug A).all :=
    .gen P (F.closedAt_impPlug hFcl hA) hPF (hsub.symm ▸ hprem')
  have hpush : Kt2Provable (F.impPlug A.all) :=
    .mp (.ofIKt2 (ikt2_impCtx_gen hFcl hA)) hgen
  exact .mp (.ofIKt2 (ikt2_iff_mpr (hFifm A.all (Formula.isClosed_all hA)))) hpush

/-- Local soundness of `(¬¬)` in `Kt2`. -/
theorem sound_dne_kt2 {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (huv : Connected R u v)
    (hprem : Kt2Provable (ifm u R Γ v A.neg.neg)) :
    Kt2Provable (ifm u R Γ v A) := by
  rcases fm_ctx hR hΓ huv with ⟨F, hFcl, _, _, hFifm, _⟩
  have hAnn : A.neg.neg.IsClosed := Formula.isClosed_neg (Formula.isClosed_neg hA)
  have hprem' : Kt2Provable (F.impPlug A.neg.neg) :=
    .mp (.ofIKt2 (ikt2_iff_mp (hFifm A.neg.neg hAnn))) hprem
  have hconc' : Kt2Provable (F.impPlug A) :=
    .mp (kt2_impCtx_map hFcl (.axDNE hA)) hprem'
  exact .mp (.ofIKt2 (ikt2_iff_mpr (hFifm A hA))) hconc'

/-- Soundness of `ifm` in `Kt2` on tree-like `TreeLabIKt2DNE` derivations. -/
theorem treeLabIKt2DNE_ifm_sound {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : TreeLabIKt2DNE R Γ lf) :
    ∀ u : WorldSym, u ∈ worldSymsRel R ∨ u = lf.world →
      Kt2Provable (ifm u R Γ lf.world lf.formula) := by
  induction h with
  | @id R₀ v A hA hpoly =>
    intro u hu
    have huv : Connected R₀ u v := hpoly.2 u (by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id) v (by simp [worldSymsCedent_singleton])
    exact .ofIKt2 (sound_id hpoly.1 hA huv)
  | @cut R₀ Γ₁ Γ₂ v A lf hpoly h1 h2 ih1 ih2 =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (Γ₁ + Γ₂) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hΓ₁ := h1.toLabIKt2DNE.isClosed_left
    have hA := h1.toLabIKt2DNE.isClosed_right
    have hΓ₂ : IsClosedCedent Γ₂ :=
      (@isClosedCedent_cons ⟨v, A⟩ Γ₂).mp h2.toLabIKt2DNE.isClosed_left |>.2
    have hC := h2.toLabIKt2DNE.isClosed_right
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
    exact .mp (.mp (.ofIKt2 (sound_cut_imp hpoly.1 hΓ₁ hΓ₂ hA hC hconn1 hconn2 huv huw))
      (ih1 u hu_p1)) (ih2 u hu)
  | @wkL R₀ Γ₀ v A lf hA hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, A⟩ ::ₘ Γ₀) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact .mp (.ofIKt2 (sound_weak_imp hpoly.1 h1.toLabIKt2DNE.isClosed_left hA
      h1.toLabIKt2DNE.isClosed_right huv huw)) (ih u hu)
  | @cntrL R₀ Γ₀ v A lf hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, A⟩ ::ₘ Γ₀) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hcl := h1.toLabIKt2DNE.isClosed_left
    have hA : A.IsClosed := ((@isClosedCedent_cons ⟨v, A⟩ _).mp hcl).1
    have hΓ₀ : IsClosedCedent Γ₀ :=
      ((@isClosedCedent_cons ⟨v, A⟩ Γ₀).mp ((@isClosedCedent_cons ⟨v, A⟩ _).mp hcl).2).2
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact .mp (.ofIKt2 (sound_cntr_imp hpoly.1 hΓ₀ hA h1.toLabIKt2DNE.isClosed_right huv huw))
      (ih u hu)
  | @impL R₀ Γ₁ Γ₂ v A B lf hpoly h1 h2 ih1 ih2 =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, .imp A B⟩ ::ₘ (Γ₁ + Γ₂)) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hΓ₁ := h1.toLabIKt2DNE.isClosed_left
    have hA := h1.toLabIKt2DNE.isClosed_right
    have hB := ((@isClosedCedent_cons ⟨v, B⟩ Γ₂).mp h2.toLabIKt2DNE.isClosed_left).1
    have hΓ₂ := ((@isClosedCedent_cons ⟨v, B⟩ Γ₂).mp h2.toLabIKt2DNE.isClosed_left).2
    have hC := h2.toLabIKt2DNE.isClosed_right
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
    exact .mp (.mp (.ofIKt2 (sound_impl_imp hpoly.1 hΓ₁ hΓ₂ hA hB hC hconn1 hconn2 huv huw))
      (ih1 u hu_p1)) (ih2 u hu)
  | @impR R₀ Γ₀ v A B hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent Γ₀ ∪
        worldSymsCedent {⟨v, .imp A B⟩} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hA := ((@isClosedCedent_cons ⟨v, A⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).1
    have hΓ₀ := ((@isClosedCedent_cons ⟨v, A⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).2
    have hB := h1.toLabIKt2DNE.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    exact .mp (.ofIKt2 (sound_impr_imp hpoly.1 hΓ₀ hA hB huv)) (ih u hu)
  | @allL R₀ Γ₀ v A C lf hA hC hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, .all A⟩ ::ₘ Γ₀) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hΓ₀ := ((@isClosedCedent_cons ⟨v, A.subst0 C⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).2
    have hD := h1.toLabIKt2DNE.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have huw : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact .mp (.ofIKt2 (sound_fal_imp hpoly.1 hΓ₀ hA hC hD huv huw)) (ih u hu)
  | @allR R₀ Γ₀ v A P hA hPΓ hPA hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent Γ₀ ∪ worldSymsCedent {⟨v, .all A⟩} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hΓ₀ := h1.toLabIKt2DNE.isClosed_left
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    exact sound_far_kt2 hpoly.1 hΓ₀ hA hPΓ hPA huv (ih u hu)
  | @boxL R₀ Γ₀ v w A lf hvw hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, .box A⟩ ::ₘ Γ₀) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hA := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).1
    have hΓ₀ := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).2
    have hC := h1.toLabIKt2DNE.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have hux : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact .mp (.ofIKt2 (sound_boxl_imp hpoly.1 hΓ₀ hA hC hvw huv hux)) (ih u hu)
  | @boxR R₀ Γ₀ v w A hwR hwΓ _ hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent Γ₀ ∪ worldSymsCedent {⟨v, .box A⟩} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hΓ₀ := h1.toLabIKt2DNE.isClosed_left
    have hA := h1.toLabIKt2DNE.isClosed_right
    have hR' := h1.isPolytreeSeq.1
    have hv_conn : ∀ z ∈ worldSymsRel R₀, Connected R₀ z v := fun z hz =>
      hpoly.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)) v
        (by simp [worldSymsCedent_singleton])
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    have hu' : u ∈ worldSymsRel (insert ⟨v, w⟩ R₀) ∨ u = w := by
      rcases hu with huR | rfl
      · exact Or.inl (worldSymsRel_mono (Finset.subset_insert _ _) huR)
      · exact Or.inl (src_mem_worldSymsRel (Finset.mem_insert_self _ _))
    exact .mp (.ofIKt2 (sound_boxr_imp hpoly.1 hR' hΓ₀ hA hwR hwΓ hv_conn huv)) (ih u hu')
  | @bboxL R₀ Γ₀ w v A lf hwv hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent (⟨v, .bbox A⟩ ::ₘ Γ₀) ∪
        worldSymsCedent {lf} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hA := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).1
    have hΓ₀ := ((@isClosedCedent_cons ⟨w, A⟩ Γ₀).mp h1.toLabIKt2DNE.isClosed_left).2
    have hC := h1.toLabIKt2DNE.isClosed_right
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_cons])
    have hux : Connected R₀ u lf.world := hpoly.2 u huin lf.world
      (by simp [worldSymsCedent_singleton])
    exact .mp (.ofIKt2 (sound_bboxl_imp hpoly.1 hΓ₀ hA hC hwv huv hux)) (ih u hu)
  | @bboxR R₀ Γ₀ w v A hwR hwΓ _ hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent Γ₀ ∪
        worldSymsCedent {⟨v, .bbox A⟩} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have hΓ₀ := h1.toLabIKt2DNE.isClosed_left
    have hA := h1.toLabIKt2DNE.isClosed_right
    have hR' := h1.isPolytreeSeq.1
    have hv_conn : ∀ z ∈ worldSymsRel R₀, Connected R₀ z v := fun z hz =>
      hpoly.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)) v
        (by simp [worldSymsCedent_singleton])
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    have hu' : u ∈ worldSymsRel (insert ⟨w, v⟩ R₀) ∨ u = w := by
      rcases hu with huR | rfl
      · exact Or.inl (worldSymsRel_mono (Finset.subset_insert _ _) huR)
      · exact Or.inl (dst_mem_worldSymsRel (Finset.mem_insert_self _ _))
    exact .mp (.ofIKt2 (sound_bboxr_imp hpoly.1 hR' hΓ₀ hA hwR hwΓ hv_conn huv)) (ih u hu')
  | @dne R₀ Γ₀ v A hA hpoly h1 ih =>
    intro u hu
    have huin : u ∈ worldSymsRel R₀ ∪ worldSymsCedent Γ₀ ∪ worldSymsCedent {⟨v, A⟩} := by
      simp only [Finset.mem_union, worldSymsCedent_singleton, Finset.mem_singleton]
      exact hu.imp Or.inl id
    have huv : Connected R₀ u v := hpoly.2 u huin v (by simp [worldSymsCedent_singleton])
    exact sound_dne_kt2 hpoly.1 h1.toLabIKt2DNE.isClosed_left hA huv (ih u hu)

/-- Soundness of `ifm` in `Kt2` on any polytree sequent derivable in `LabIKt2DNE`. -/
theorem labIKt2DNE_ifm_sound {R : RelCtx} {Γ : Cedent} {w : WorldSym} {A : Formula}
    (hpoly : IsPolytreeSeq R Γ {⟨w, A⟩}) (h : LabIKt2DNE R Γ ⟨w, A⟩)
    {u : WorldSym} (hu : u ∈ worldSymsRel R ∨ u = w) :
    Kt2Provable (ifm u R Γ w A) :=
  treeLabIKt2DNE_ifm_sound (labIKt2DNE_tree_like hpoly h) u hu

end

end Papers.arxiv_2602_06253
