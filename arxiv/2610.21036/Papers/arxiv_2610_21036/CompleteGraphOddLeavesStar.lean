module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.ConstructionTools

/-!
# Rainbow-Star One-Factorization Modification for Construction I (`arXiv:2610.21036`)

Formalizes the modified rainbow-star `1`-factorizations used for palette families `S_A` and `S_B`
in Construction I (`\label{c-odd-leaves}`, Section 3.3) of Jiangxu Kong, "Linear bounds for
rich-neighbor edge-colorings" (`arXiv:2610.21036`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

/-! ### Modified Rainbow One-Factorization (`S_A`, `S_B`) -/

section RainbowStar

/-- Domain of the modified rainbow-star `1`-factorization for `S_A` and `S_B`. -/
inductive OddStarDom (h : ℕ) : Type
  | z₀ | z₁ | z₂ | L (i : Fin (2 * h - 1)) | C (k : Fin (2 * h))
  deriving DecidableEq

/-- Existence of the rainbow-star `1`-factorization modification on `OddStarDom h` (`2 ≤ h`)
parameterized by an `h`-element subset `C_sub` of `Fin (2 * h)`. -/
theorem exists_oddRainbowStarMatching {h : ℕ} (hh : 2 ≤ h)
    (C_sub : Finset (Fin (2 * h))) (hC_sub : C_sub.card = h) :
    ∃ (aStar : Fin (2 * h - 1)) (U V : Finset (Fin (2 * h - 1))) (m : U ≃ V)
      (σ : Fin (2 * h - 1) → OddStarDom h → OddStarDom h),
      Disjoint U V ∧ aStar ∉ U ∧ aStar ∉ V ∧ U.card = h - 1 ∧ V.card = h - 1 ∧
      (∀ i, i = aStar ∨ i ∈ U ∨ i ∈ V) ∧
      (∀ t, Function.Involutive (σ t)) ∧
      (∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂) ∧
      (∀ t i, σ t (.L i) ≠ .L i) ∧
      (∀ t d₁ d₂, d₁ ≠ d₂ → σ t d₁ = d₂ →
        (∃ i, s(d₁, d₂) = s(.z₀, .L i)) ∨
        (∃ i j, i ≠ j ∧ s(d₁, d₂) = s(.L i, .L j) ∧
          ∀ u' : U, s(i, j) ≠ s(u'.1, (m u').1)) ∨
        (∃ u' : U, s(d₁, d₂) = s(.z₁, .L u'.1)) ∨
        (∃ v' : V, s(d₁, d₂) = s(.z₂, .L v'.1)) ∨
        (∃ k ∈ C_sub, s(d₁, d₂) = s(.z₁, .C k))) ∧
      (∀ i j, i ≠ j → (∀ u' : U, s(i, j) ≠ s(u'.1, (m u').1)) →
        ∃ t, σ t (.L i) = .L j) ∧
      (∀ i, ∃ t, σ t .z₀ = .L i) ∧
      (∀ u' : U, ∃ t, σ t .z₁ = .L u'.1) ∧
      (∀ v' : V, ∃ t, σ t .z₂ = .L v'.1) ∧
      (∀ k ∈ C_sub, ∃ t, σ t .z₁ = .C k) := by
  classical
  let aStar : Fin (2 * h - 1) := ⟨0, by omega⟩
  have hcard_opt : Fintype.card (Option (Fin (2 * h - 1))) = 2 * h := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  obtain ⟨φ, U₀, V₀, m₀, hφ_prop, _, hφ_cov, hUV₀_disj, hxU₀, hxV₀, hyU₀, hyV₀,
    hU₀_card, hV₀_card, hUV₀_union, hrainbow⟩ :=
    exists_oneFactorization_rainbow_missing_two (V := Option (Fin (2 * h - 1))) hh hcard_opt
      (show (none : Option (Fin (2 * h - 1))) ≠ some aStar by simp)
  let U : Finset (Fin (2 * h - 1)) := Finset.univ.filter fun i ↦ some i ∈ U₀
  let V : Finset (Fin (2 * h - 1)) := Finset.univ.filter fun i ↦ some i ∈ V₀
  have hmemU : ∀ i, i ∈ U ↔ some i ∈ U₀ := fun i ↦ by simp [U]
  have hmemV : ∀ i, i ∈ V ↔ some i ∈ V₀ := fun i ↦ by simp [V]
  let eU : U ≃ U₀ :=
    { toFun := fun u ↦ ⟨some u.1, (hmemU u.1).mp u.2⟩
      invFun := fun u ↦ ⟨Option.get u.1 (Option.isSome_iff_ne_none.mpr fun h' ↦ hxU₀ (h' ▸ u.2)),
        (hmemU _).mpr (by simp [u.2])⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Option.some_get _) }
  let eV : V ≃ V₀ :=
    { toFun := fun v ↦ ⟨some v.1, (hmemV v.1).mp v.2⟩
      invFun := fun v ↦ ⟨Option.get v.1 (Option.isSome_iff_ne_none.mpr fun h' ↦ hxV₀ (h' ▸ v.2)),
        (hmemV _).mpr (by simp [v.2])⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Option.some_get _) }
  let m : U ≃ V := (eU.trans m₀).trans eV.symm
  have hm_eq : ∀ u : U, (some (m u).1 : Option (Fin (2 * h - 1))) = (m₀ (eU u)).1 := fun u ↦ by
    simp [m, eV]
  have hUV_disj : Disjoint U V := Finset.disjoint_left.mpr fun i hiU hiV ↦
    Finset.disjoint_left.mp hUV₀_disj ((hmemU i).mp hiU) ((hmemV i).mp hiV)
  have haU : aStar ∉ U := fun h ↦ hyU₀ ((hmemU aStar).mp h)
  have haV : aStar ∉ V := fun h ↦ hyV₀ ((hmemV aStar).mp h)
  have hU_card : U.card = h - 1 := by
    rw [← Fintype.card_coe, Fintype.card_congr eU, Fintype.card_coe, hU₀_card]
  have hV_card : V.card = h - 1 := by
    rw [← Fintype.card_coe, Fintype.card_congr eV, Fintype.card_coe, hV₀_card]
  have hUV_cover : ∀ i, i = aStar ∨ i ∈ U ∨ i ∈ V := fun i ↦ by
    by_cases hia : i = aStar
    · exact Or.inl hia
    · have hm_mem : (some i : Option (Fin (2 * h - 1))) ∈ Finset.univ \ {none, some aStar} := by
        simp [hia]
      rw [← hUV₀_union, Finset.mem_union] at hm_mem
      exact Or.inr <| hm_mem.imp (hmemU i).mpr (hmemV i).mpr
  let pL (t : Fin (2 * h - 1)) (q : Option (Fin (2 * h - 1))) : Option (Fin (2 * h - 1)) :=
    (hφ_cov q t).choose
  have hpL_ne : ∀ t q, q ≠ pL t q := fun t q ↦ (hφ_cov q t).choose_spec.choose
  have hpL_get : ∀ t q, φ.get q (pL t q) (hpL_ne t q) = t :=
    fun t q ↦ (hφ_cov q t).choose_spec.choose_spec
  have hpL_invol : ∀ t q, pL t (pL t q) = q := fun t q ↦
    (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ_prop)
      (pL t q) (pL t (pL t q)) q (hpL_ne t (pL t q)) (hpL_ne t q).symm
      (by rw [← φ.get_eq, ← φ.get_eq, hpL_get t (pL t q),
        SimpleGraph.EdgeLabeling.get_comm q (pL t q) (hpL_ne t q).symm, hpL_get t q])
  have hpL_eq_iff : ∀ t {q₁ q₂} (hne : q₁ ≠ q₂), pL t q₁ = q₂ ↔ φ.get q₁ q₂ hne = t :=
    fun t q₁ q₂ hne ↦ ⟨fun heq ↦ heq ▸ hpL_get t q₁, fun hcol ↦
      (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ_prop)
        q₁ (pL t q₁) q₂ _ hne ((hpL_get t q₁).trans hcol.symm)⟩
  have hne_u_mu : ∀ u : U, (some u.1 : Option (Fin (2 * h - 1))) ≠ some (m u).1 := fun u h ↦
    Finset.disjoint_left.mp hUV_disj u.2 (Option.some.inj h ▸ (m u).2)
  let rCol : U → Fin (2 * h - 1) := fun u ↦ φ.get (some u.1) (some (m u).1) (hne_u_mu u)
  have hrCol_inj : Function.Injective rCol := fun u₁ u₂ heq ↦ eU.injective <| by
    have hne1 : ((eU u₁ : U₀) : Option (Fin (2 * h - 1))) ≠ (m₀ (eU u₁)).1 :=
      (hm_eq u₁) ▸ hne_u_mu u₁
    have hne2 : ((eU u₂ : U₀) : Option (Fin (2 * h - 1))) ≠ (m₀ (eU u₂)).1 :=
      (hm_eq u₂) ▸ hne_u_mu u₂
    refine hrainbow (eU u₁) (eU u₂) hne1 hne2 ?_
    have hg1 : φ.get ((eU u₁ : U₀) : Option _) (m₀ (eU u₁)).1 hne1 = rCol u₁ := by
      dsimp only [rCol, eU]; congr 1; exact (hm_eq u₁).symm
    have hg2 : φ.get ((eU u₂ : U₀) : Option _) (m₀ (eU u₂)).1 hne2 = rCol u₂ := by
      dsimp only [rCol, eU]; congr 1; exact (hm_eq u₂).symm
    exact hg1.trans (heq.trans hg2.symm)
  let modCols : Finset (Fin (2 * h - 1)) := Finset.univ.image rCol
  have hdiff_card : (Finset.univ \ modCols).card = C_sub.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hrCol_inj, Finset.card_univ, Fintype.card_coe, hU_card,
      hC_sub]
    omega
  let bijC : ↥(Finset.univ \ modCols) ≃ ↥C_sub :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hdiff_card])
  let uOf (t : Fin (2 * h - 1)) (ht : t ∈ modCols) : U := (Finset.mem_image.mp ht).choose
  have huOf_spec : ∀ t (ht : t ∈ modCols), rCol (uOf t ht) = t :=
    fun t ht ↦ (Finset.mem_image.mp ht).choose_spec.2
  have hne_mu_u : ∀ t (ht : t ∈ modCols), (m (uOf t ht)).1 ≠ (uOf t ht).1 := fun t ht h ↦
    Finset.disjoint_left.mp hUV_disj (uOf t ht).2 (h ▸ (m (uOf t ht)).2)
  let ofOpt : Option (Fin (2 * h - 1)) → OddStarDom h | none => .z₀ | some i => .L i
  have hofOpt_inj : Function.Injective ofOpt := by
    rintro (_ | _) (_ | _) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (OddStarDom.L.inj h)
  let σ : Fin (2 * h - 1) → OddStarDom h → OddStarDom h := fun t d ↦
    match d with
    | .z₁ =>
      if ht : t ∈ modCols then .L (uOf t ht).1
      else .C (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1
    | .z₂ => if ht : t ∈ modCols then .L (m (uOf t ht)).1 else .z₂
    | .C k =>
      if ht : t ∈ modCols then .C k
      else if k = (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1 then .z₁ else .C k
    | .z₀ => ofOpt (pL t none)
    | .L i =>
      if ht : t ∈ modCols then
        if i = (uOf t ht).1 then .z₁
        else if i = (m (uOf t ht)).1 then .z₂
        else ofOpt (pL t (some i))
      else ofOpt (pL t (some i))
  have hσ_z₁_mem : ∀ {t} (ht : t ∈ modCols), σ t .z₁ = .L (uOf t ht).1 := fun ht ↦ by
    simp [σ, ht]
  have hσ_z₁_not : ∀ {t} (ht : t ∉ modCols),
      σ t .z₁ = .C (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1 := fun ht ↦ by
    simp [σ, ht]
  have hσ_z₂_mem : ∀ {t} (ht : t ∈ modCols), σ t .z₂ = .L (m (uOf t ht)).1 := fun ht ↦ by
    simp [σ, ht]
  have hσ_z₂_not : ∀ {t} (ht : t ∉ modCols), σ t .z₂ = .z₂ := fun ht ↦ by simp [σ, ht]
  have hσ_C_hit : ∀ {t} (ht : t ∉ modCols),
      σ t (.C (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1) = .z₁ := fun ht ↦ by
    simp [σ, ht]
  have hσ_C_not : ∀ {t} {k} (hk : ¬ (t ∉ modCols ∧
      ∀ ht : t ∉ modCols, k = (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1)),
      σ t (.C k) = .C k := fun {t} {k} hk ↦ by
    by_cases ht : t ∈ modCols
    · simp [σ, ht]
    · have hne : k ≠ (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1 :=
        fun h2 ↦ hk ⟨ht, fun _ ↦ h2⟩
      simp [σ, ht, hne]
  have hσ_z₀ : ∀ t, σ t .z₀ = ofOpt (pL t none) := fun _ ↦ rfl
  have hσ_L_not : ∀ {t} (ht : t ∉ modCols) i, σ t (.L i) = ofOpt (pL t (some i)) := fun ht _ ↦ by
    simp [σ, ht]
  have hσ_L_u : ∀ {t} (ht : t ∈ modCols), σ t (.L (uOf t ht).1) = .z₁ := fun ht ↦ by simp [σ, ht]
  have hσ_L_mu : ∀ {t} (ht : t ∈ modCols), σ t (.L (m (uOf t ht)).1) = .z₂ := fun ht ↦ by
    simp [σ, ht, hne_mu_u _ ht]
  have hσ_L_ofOpt : ∀ {t} (ht : t ∈ modCols) {i},
      i ≠ (uOf t ht).1 → i ≠ (m (uOf t ht)).1 → σ t (.L i) = ofOpt (pL t (some i)) :=
    fun {t} ht {i} h1 h2 ↦ by simp [σ, ht, h1, h2]
  have hpL_uv : ∀ t (ht : t ∈ modCols),
      pL t (some (uOf t ht).1) = some (m (uOf t ht)).1 ∧
      pL t (some (m (uOf t ht)).1) = some (uOf t ht).1 := fun t ht ↦ by
    have hp1 : pL t (some (uOf t ht).1) = some (m (uOf t ht)).1 :=
      (hpL_eq_iff t (hne_u_mu (uOf t ht))).mpr (huOf_spec t ht)
    exact ⟨hp1, by rw [← hp1, hpL_invol]⟩
  have hpL_not_uv : ∀ t (ht : t ∈ modCols) q, q ≠ some (uOf t ht).1 → q ≠ some (m (uOf t ht)).1 →
      pL t q ≠ some (uOf t ht).1 ∧ pL t q ≠ some (m (uOf t ht)).1 := fun t ht q h1 h2 ↦
    ⟨fun h ↦ h2 (by have := congrArg (pL t) h; rwa [hpL_invol, (hpL_uv t ht).1] at this),
     fun h ↦ h1 (by have := congrArg (pL t) h; rwa [hpL_invol, (hpL_uv t ht).2] at this)⟩
  have hσ_ofOpt : ∀ t q, (∀ ht : t ∈ modCols, q ≠ some (uOf t ht).1 ∧ q ≠ some (m (uOf t ht)).1) →
      σ t (ofOpt q) = ofOpt (pL t q) := fun t q hq ↦ by
    rcases q with _ | i
    · rfl
    · by_cases ht : t ∈ modCols
      · exact hσ_L_ofOpt ht (fun h ↦ (hq ht).1 (congrArg some h))
          (fun h ↦ (hq ht).2 (congrArg some h))
      · exact hσ_L_not ht i
  have hσ_invol : ∀ t d, σ t (σ t d) = d := fun t d ↦ by
    cases d with
    | z₁ =>
      by_cases ht : t ∈ modCols
      · rw [hσ_z₁_mem ht, hσ_L_u ht]
      · rw [hσ_z₁_not ht, hσ_C_hit ht]
    | z₂ =>
      by_cases ht : t ∈ modCols
      · rw [hσ_z₂_mem ht, hσ_L_mu ht]
      · rw [hσ_z₂_not ht, hσ_z₂_not ht]
    | C k =>
      by_cases hk : ∃ ht : t ∉ modCols,
          k = (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1
      · obtain ⟨ht, rfl⟩ := hk; rw [hσ_C_hit ht, hσ_z₁_not ht]
      · have hk' : ¬ (t ∉ modCols ∧ ∀ ht : t ∉ modCols,
            k = (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1) :=
          fun ⟨ht, h'⟩ ↦ hk ⟨ht, h' ht⟩
        rw [hσ_C_not hk', hσ_C_not hk']
    | z₀ =>
      change σ t (ofOpt (pL t none)) = ofOpt none
      rw [hσ_ofOpt t (pL t none) (fun ht ↦ hpL_not_uv t ht none (by simp) (by simp)), hpL_invol]
    | L i =>
      by_cases ht : t ∈ modCols
      · by_cases h1 : i = (uOf t ht).1
        · rw [h1, hσ_L_u ht, hσ_z₁_mem ht]
        · by_cases h2 : i = (m (uOf t ht)).1
          · rw [h2, hσ_L_mu ht, hσ_z₂_mem ht]
          · rw [hσ_L_ofOpt ht h1 h2, hσ_ofOpt t (pL t (some i)) fun ht' ↦
              hpL_not_uv t ht' (some i) (fun h ↦ h1 (Option.some.inj h))
                (fun h ↦ h2 (Option.some.inj h)), hpL_invol]
      · rw [hσ_L_not ht i, hσ_ofOpt t (pL t (some i)) fun ht' ↦ (ht ht').elim, hpL_invol]
  have hσ_L_z₁_iff : ∀ t i, σ t (.L i) = .z₁ ↔ ∃ ht : t ∈ modCols, i = (uOf t ht).1 := fun t i ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨ht, hi⟩ ↦ hi ▸ hσ_L_u ht⟩
    by_cases ht : t ∈ modCols
    · by_cases h1 : i = (uOf t ht).1
      · exact ⟨ht, h1⟩
      · by_cases h2 : i = (m (uOf t ht)).1
        · rw [h2, hσ_L_mu ht] at h; cases h
        · rw [hσ_L_ofOpt ht h1 h2] at h
          cases hp : pL t (some i) <;> simp only [ofOpt, hp] at h <;> cases h
    · rw [hσ_L_not ht] at h
      cases hp : pL t (some i) <;> simp only [ofOpt, hp] at h <;> cases h
  have hσ_L_z₂_iff : ∀ t i, σ t (.L i) = .z₂ ↔ ∃ ht : t ∈ modCols, i = (m (uOf t ht)).1 :=
      fun t i ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨ht, hi⟩ ↦ hi ▸ hσ_L_mu ht⟩
    by_cases ht : t ∈ modCols
    · by_cases h1 : i = (uOf t ht).1
      · rw [h1, hσ_L_u ht] at h; cases h
      · by_cases h2 : i = (m (uOf t ht)).1
        · exact ⟨ht, h2⟩
        · rw [hσ_L_ofOpt ht h1 h2] at h
          cases hp : pL t (some i) <;> simp only [ofOpt, hp] at h <;> cases h
    · rw [hσ_L_not ht] at h
      cases hp : pL t (some i) <;> simp only [ofOpt, hp] at h <;> cases h
  have hσ_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂ := by
    intro t₁ t₂ d₁ d₂ hne h1 h2
    cases d₁ with
    | z₁ =>
      by_cases ht1 : t₁ ∈ modCols <;> by_cases ht2 : t₂ ∈ modCols
      · rw [hσ_z₁_mem ht1] at h1; rw [hσ_z₁_mem ht2] at h2
        have hu : uOf t₁ ht1 = uOf t₂ ht2 := Subtype.ext (OddStarDom.L.inj (h1.trans h2.symm))
        rw [← huOf_spec t₁ ht1, ← huOf_spec t₂ ht2, hu]
      · rw [hσ_z₁_mem ht1] at h1; rw [hσ_z₁_not ht2] at h2; cases h1.trans h2.symm
      · rw [hσ_z₁_not ht1] at h1; rw [hσ_z₁_mem ht2] at h2; cases h1.trans h2.symm
      · rw [hσ_z₁_not ht1] at h1; rw [hσ_z₁_not ht2] at h2
        exact congrArg Subtype.val
          (bijC.injective (Subtype.ext (OddStarDom.C.inj (h1.trans h2.symm))))
    | z₂ =>
      by_cases ht1 : t₁ ∈ modCols
      swap; · rw [hσ_z₂_not ht1] at h1; exact absurd h1 hne
      by_cases ht2 : t₂ ∈ modCols
      swap; · rw [hσ_z₂_not ht2] at h2; exact absurd h2 hne
      rw [hσ_z₂_mem ht1] at h1; rw [hσ_z₂_mem ht2] at h2
      have hu : uOf t₁ ht1 = uOf t₂ ht2 :=
        m.injective (Subtype.ext (OddStarDom.L.inj (h1.trans h2.symm)))
      rw [← huOf_spec t₁ ht1, ← huOf_spec t₂ ht2, hu]
    | C k =>
      have hk1 : ∃ ht1 : t₁ ∉ modCols,
          k = (bijC ⟨t₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht1⟩⟩).1 :=
        by_contra fun hc ↦ by
          rw [hσ_C_not fun ⟨ht, h'⟩ ↦ hc ⟨ht, h' ht⟩] at h1; exact hne h1
      have hk2 : ∃ ht2 : t₂ ∉ modCols,
          k = (bijC ⟨t₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht2⟩⟩).1 :=
        by_contra fun hc ↦ by
          rw [hσ_C_not fun ⟨ht, h'⟩ ↦ hc ⟨ht, h' ht⟩] at h2; exact hne h2
      exact congrArg Subtype.val
        (bijC.injective (Subtype.ext (hk1.choose_spec.symm.trans hk2.choose_spec)))
    | z₀ =>
      rw [hσ_z₀] at h1 h2
      have hpL_eq : pL t₁ none = pL t₂ none := hofOpt_inj (h1.trans h2.symm)
      rw [← hpL_get t₁ none, (hpL_eq_iff t₂ (hpL_ne t₁ none)).mp hpL_eq.symm]
    | L i =>
      by_cases hd2 : d₂ = .z₁
      · subst hd2
        obtain ⟨ht1, h1'⟩ := (hσ_L_z₁_iff t₁ i).mp h1
        obtain ⟨ht2, h2'⟩ := (hσ_L_z₁_iff t₂ i).mp h2
        have hu : uOf t₁ ht1 = uOf t₂ ht2 := Subtype.ext (h1'.symm.trans h2')
        rw [← huOf_spec t₁ ht1, ← huOf_spec t₂ ht2, hu]
      · by_cases hd2' : d₂ = .z₂
        · subst hd2'
          obtain ⟨ht1, h1'⟩ := (hσ_L_z₂_iff t₁ i).mp h1
          obtain ⟨ht2, h2'⟩ := (hσ_L_z₂_iff t₂ i).mp h2
          have hu : uOf t₁ ht1 = uOf t₂ ht2 := m.injective (Subtype.ext (h1'.symm.trans h2'))
          rw [← huOf_spec t₁ ht1, ← huOf_spec t₂ ht2, hu]
        · have hnot1 : ∀ ht : t₁ ∈ modCols, i ≠ (uOf t₁ ht).1 ∧ i ≠ (m (uOf t₁ ht)).1 :=
            fun ht ↦ ⟨fun he ↦ hd2 (h1 ▸ (he ▸ hσ_L_u ht)), fun he ↦ hd2' (h1 ▸ (he ▸ hσ_L_mu ht))⟩
          have hnot2 : ∀ ht : t₂ ∈ modCols, i ≠ (uOf t₂ ht).1 ∧ i ≠ (m (uOf t₂ ht)).1 :=
            fun ht ↦ ⟨fun he ↦ hd2 (h2 ▸ (he ▸ hσ_L_u ht)), fun he ↦ hd2' (h2 ▸ (he ▸ hσ_L_mu ht))⟩
          have hp1 : σ t₁ (.L i) = ofOpt (pL t₁ (some i)) := by
            by_cases ht : t₁ ∈ modCols
            exacts [hσ_L_ofOpt ht (hnot1 ht).1 (hnot1 ht).2, hσ_L_not ht i]
          have hp2 : σ t₂ (.L i) = ofOpt (pL t₂ (some i)) := by
            by_cases ht : t₂ ∈ modCols
            exacts [hσ_L_ofOpt ht (hnot2 ht).1 (hnot2 ht).2, hσ_L_not ht i]
          have hpL_eq : pL t₁ (some i) = pL t₂ (some i) :=
            hofOpt_inj ((hp1.symm.trans h1).trans (hp2.symm.trans h2).symm)
          rw [← hpL_get t₁ (some i), (hpL_eq_iff t₂ (hpL_ne t₁ (some i))).mp hpL_eq.symm]
  have hnot_rainbow : ∀ t q₁ q₂, q₁ ≠ q₂ → pL t q₁ = q₂ →
      (∀ ht : t ∈ modCols, q₁ ≠ some (uOf t ht).1 ∧ q₁ ≠ some (m (uOf t ht)).1) →
      ∀ u' : U, s(q₁, q₂) ≠ s(some u'.1, some (m u').1) := by
    intro t q₁ q₂ hne hpL hnot u' hbad
    have hr : rCol u' = t := by
      rcases Sym2.eq_iff.mp hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hpL_eq_iff t hne).mp hpL
      · exact (hpL_eq_iff t (hne_u_mu u')).mp (by rw [← hpL, hpL_invol])
    have ht : t ∈ modCols := Finset.mem_image.mpr ⟨u', Finset.mem_univ _, hr⟩
    have hu_eq : u' = uOf t ht := hrCol_inj (hr.trans (huOf_spec t ht).symm)
    rcases Sym2.eq_iff.mp hbad with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (hnot ht).1 (by rw [hu_eq])
    · exact (hnot ht).2 (by rw [hu_eq])
  refine ⟨aStar, U, V, m, σ, hUV_disj, haU, haV, hU_card, hV_card, hUV_cover,
    hσ_invol, hσ_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i h
    by_cases ht : t ∈ modCols
    · by_cases h1 : i = (uOf t ht).1
      · rw [h1, hσ_L_u ht] at h; cases h
      · by_cases h2 : i = (m (uOf t ht)).1
        · rw [h2, hσ_L_mu ht] at h; cases h
        · rw [hσ_L_ofOpt ht h1 h2] at h
          exact hpL_ne t (some i) (hofOpt_inj (by simpa [ofOpt] using h.symm))
    · rw [hσ_L_not ht] at h
      exact hpL_ne t (some i) (hofOpt_inj (by simpa [ofOpt] using h.symm))
  · intro t d₁ d₂ hne h1
    cases d₁ with
    | z₁ =>
      by_cases ht : t ∈ modCols
      · rw [hσ_z₁_mem ht] at h1; exact Or.inr <| Or.inr <| Or.inl ⟨uOf t ht, by rw [← h1]⟩
      · rw [hσ_z₁_not ht] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨_, (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).2, by rw [← h1]⟩
    | z₂ =>
      by_cases ht : t ∈ modCols
      · rw [hσ_z₂_mem ht] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨m (uOf t ht), by rw [← h1]⟩
      · rw [hσ_z₂_not ht] at h1; exact absurd h1 hne
    | C k =>
      by_cases hk : ∃ ht : t ∉ modCols,
          k = (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).1
      · obtain ⟨ht, rfl⟩ := hk; rw [hσ_C_hit ht] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨_, (bijC ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩).2,
            by rw [← h1, Sym2.eq_swap]⟩
      · rw [hσ_C_not fun ⟨ht, h'⟩ ↦ hk ⟨ht, h' ht⟩] at h1; exact absurd h1 hne
    | z₀ =>
      rw [hσ_z₀] at h1
      cases hq : pL t none with
      | none => exact absurd hq.symm (hpL_ne t none)
      | some j => exact Or.inl ⟨j, by simpa [ofOpt, hq] using congrArg (Sym2.mk .z₀) h1.symm⟩
    | L i =>
      by_cases hcase1 : ∃ ht : t ∈ modCols, i = (uOf t ht).1
      · obtain ⟨ht, rfl⟩ := hcase1; rw [hσ_L_u ht] at h1
        exact Or.inr <| Or.inr <| Or.inl ⟨uOf t ht, by rw [← h1, Sym2.eq_swap]⟩
      · by_cases hcase2 : ∃ ht : t ∈ modCols, i = (m (uOf t ht)).1
        · obtain ⟨ht, rfl⟩ := hcase2; rw [hσ_L_mu ht] at h1
          exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨m (uOf t ht), by rw [← h1, Sym2.eq_swap]⟩
        · have hnot : ∀ ht : t ∈ modCols,
              some i ≠ some (uOf t ht).1 ∧ some i ≠ some (m (uOf t ht)).1 := fun ht ↦
            ⟨fun h ↦ hcase1 ⟨ht, Option.some.inj h⟩, fun h ↦ hcase2 ⟨ht, Option.some.inj h⟩⟩
          have hpL_eq : σ t (.L i) = ofOpt (pL t (some i)) := by
            by_cases ht : t ∈ modCols
            exacts [hσ_L_ofOpt ht (fun h ↦ hcase1 ⟨ht, h⟩) (fun h ↦ hcase2 ⟨ht, h⟩), hσ_L_not ht i]
          rw [hpL_eq] at h1
          cases hq : pL t (some i) with
          | none =>
            exact Or.inl ⟨i,
              by simpa [ofOpt, hq] using congrArg (Sym2.mk (.L i)) h1.symm |>.trans Sym2.eq_swap⟩
          | some j =>
            have hij : i ≠ j := fun h ↦ hpL_ne t (some i) (by rw [hq, h])
            refine Or.inr <| Or.inl ⟨i, j, hij,
              by simpa [ofOpt, hq] using congrArg (Sym2.mk (.L i)) h1.symm, fun u' hbad ↦ ?_⟩
            exact hnot_rainbow t (some i) (pL t (some i)) (hpL_ne t (some i)) rfl hnot u' <| by
              rw [hq]
              rcases Sym2.eq_iff.mp hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [rfl, Sym2.eq_swap]
  · intro i j hij hnot_r
    have hne_opt : (some i : Option (Fin (2 * h - 1))) ≠ some j := fun h ↦ hij (Option.some.inj h)
    let t := φ.get (some i) (some j) hne_opt
    refine ⟨t, ?_⟩
    have hpL_ij : pL t (some i) = some j := (hpL_eq_iff t hne_opt).mpr rfl
    by_cases ht : t ∈ modCols
    · have h1 : i ≠ (uOf t ht).1 := fun hi ↦ hnot_r (uOf t ht) <| by
        have hm : j = (m (uOf t ht)).1 := Option.some.inj <| by
          rw [← (hpL_uv t ht).1, ← hi, hpL_ij]
        rw [hi, hm]
      have h2 : i ≠ (m (uOf t ht)).1 := fun hi ↦ hnot_r (uOf t ht) <| by
        have hm : j = (uOf t ht).1 := Option.some.inj <| by
          rw [← (hpL_uv t ht).2, ← hi, hpL_ij]
        rw [hi, hm, Sym2.eq_swap]
      rw [hσ_L_ofOpt ht h1 h2, hpL_ij]
    · rw [hσ_L_not ht i, hpL_ij]
  · intro i
    have hne : (none : Option (Fin (2 * h - 1))) ≠ some i := by simp
    exact ⟨φ.get none (some i) hne, by rw [hσ_z₀, (hpL_eq_iff _ hne).mpr rfl]⟩
  · intro u'
    have ht : rCol u' ∈ modCols := Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩
    exact ⟨rCol u', by rw [hσ_z₁_mem ht, hrCol_inj (huOf_spec (rCol u') ht)]⟩
  · intro v'
    have ht : rCol (m.symm v') ∈ modCols := Finset.mem_image.mpr ⟨m.symm v', Finset.mem_univ _, rfl⟩
    exact ⟨rCol (m.symm v'), by
      rw [hσ_z₂_mem ht, hrCol_inj (huOf_spec (rCol (m.symm v')) ht), Equiv.apply_symm_apply]⟩
  · intro k hk
    let t := (bijC.symm ⟨k, hk⟩).1
    have ht : t ∉ modCols := (Finset.mem_sdiff.mp (bijC.symm ⟨k, hk⟩).2).2
    exact ⟨t, by rw [hσ_z₁_not ht]; simp [t]⟩

end RainbowStar

end Papers.arxiv_2610_21036
