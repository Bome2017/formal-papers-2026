module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.Coordinates
public import Papers.arxiv_2609_26762.GraphAut
public import Papers.arxiv_2609_26762.SubsetSums

/-!
# Classification and Enumeration of Magic-Faced Hypercubes

Formalization of Sections 1 and 3 of Manjul Bhargava's *The existence and uniqueness of magic-faced
hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes*
(`arXiv:2609.26762v2`), proved under standard Lean axioms: canonical constructions
(`stdEvenMagicFaced`, `stdOddMagicFaced`), Figure `mfh` face-magic constant
(`isMagicFaced_face_const`), Theorems `thm:folded`, `thm:folded2`, `thm:main` (including the
faithful permutation actions of $G_n$ and $G_{n,j}$ in $S_{2^n}$), the Remark on mismatched
folded structures, the antipodal-quotient description $FQ_n \cong Q_{n+1}/\pm$
(`foldedHypercubeGraph_iso_foldedGraph`), and Theorem `thm:associative` (including the `n = 1`
boundary witness `exists_associative_magicFaced_one`).
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators Papers.arxiv_2609_26762

/-- Canonical `Fintype` instance on magic-faced hypercubes of dimension `n`. -/
noncomputable instance instFintypeMagicFaced (n : ℕ) :
    Fintype {A : (Fin n → Bool) → ℕ // IsMagicFaced A} :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun A : {A : (Fin n → Bool) → ℕ // IsMagicFaced A} ↦ fun x : Fin n → Bool ↦
      (⟨A.1 x, Nat.lt_succ_of_le
        (((isMagicFaced_iff A.1).mp A.2).2.mapsTo (Set.mem_univ x)).2⟩ : Fin (2 ^ n + 1)))
    (fun _ _ h ↦ Subtype.ext (funext fun x ↦ congrArg Fin.val (congrFun h x))))

/-- Canonical `Fintype` instance on associative magic-faced hypercubes of dimension `n`. -/
noncomputable instance instFintypeAssociativeMagicFaced (n : ℕ) :
    Fintype {A : (Fin n → Bool) → ℕ // IsMagicFaced A ∧ IsAssociative A} :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun A : {A : (Fin n → Bool) → ℕ // IsMagicFaced A ∧ IsAssociative A} ↦
      (⟨A.1, A.2.1⟩ : {A : (Fin n → Bool) → ℕ // IsMagicFaced A}))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {A // IsMagicFaced A} → _) h)))

/-! ### Private combinatorial, coordinate, and graph-automorphism helpers -/

private theorem card_vertex_eq (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_bool, Fintype.card_fin]

private theorem isMagicFaced_bijOn {n : ℕ} {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    Set.BijOn A Set.univ (Set.Icc 1 (2 ^ n)) := ((isMagicFaced_iff A).mp hA).2
private theorem isMagicFaced_injective {n : ℕ} {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    Function.Injective A :=
  fun _ _ h ↦ (isMagicFaced_bijOn hA).injOn (Set.mem_univ _) (Set.mem_univ _) h
private theorem range_val_eq_fin_val (n : ℕ) :
    (Finset.range n).val = (Finset.univ : Finset (Fin n)).val.map Fin.val :=
  congrArg Finset.val (by
    ext k; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩ :
    Finset.range n = (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩)
private theorem multiset_map_fin_succ {n : ℕ} {α : Type*} (b : Fin (n + 1) → α) :
    Finset.univ.val.map b = b 0 ::ₘ Finset.univ.val.map (fun i : Fin n ↦ b i.succ) := by
  rw [show (Finset.univ : Finset (Fin (n + 1))).val =
    0 ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ by
      simpa using congrArg Finset.val (Fin.univ_succ (n := n)),
    Multiset.map_cons, Multiset.map_map]; rfl
private theorem sum_fin_pow_two_nat (n : ℕ) : ∑ i : Fin n, 2 ^ i.1 = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); rw [pow_succ]; omega
private theorem sum_fin_pow_two_real (n : ℕ) : ∑ i : Fin n, (2 : ℝ) ^ i.1 = (2 : ℝ) ^ n - 1 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_fin_pow_two_nat n)
  rw [Nat.cast_sum, Nat.cast_sub (Nat.one_le_pow n 2 (by omega))] at h; simpa using h
private theorem natCast_coordHypercube {n : ℕ} (a₀ : ℕ) (b : Fin (n + 1) → ℕ) (x : Fin n → Bool) :
    ((coordHypercube a₀ b x : ℕ) : ℝ) = coordHypercube (a₀ : ℝ) (fun k ↦ (b k : ℝ)) x := by
  by_cases h : Even (vertexSupport x).card <;>
    simp [coordHypercube_apply_even, coordHypercube_apply_odd, h]
private theorem coordHypercube_add_const {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube a₀ b x = a₀ + coordHypercube 0 b x := by
  by_cases h : Even (vertexSupport x).card <;>
    simp [coordHypercube_apply_even, coordHypercube_apply_odd, h, add_assoc]

private theorem bijOn_Icc_iff_sub_one_range {α : Type*} (f : α → ℕ) (m : ℕ) :
    Set.BijOn f Set.univ (Set.Icc 1 m) ↔
      Set.BijOn (fun x ↦ (f x : ℝ) - 1) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range m : Set ℕ)) := by
  refine ⟨fun h ↦ ⟨fun x _ ↦ ?_, fun x _ y _ hEq ↦ ?_, fun y hy ↦ ?_⟩,
    fun h ↦ ⟨fun x _ ↦ ?_, fun x _ y _ hEq ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rcases h.mapsTo (Set.mem_univ x) with ⟨h1, hm⟩
    exact ⟨f x - 1, Finset.mem_range.mpr (by omega), by rw [Nat.cast_sub h1, Nat.cast_one]⟩
  · exact h.injOn (Set.mem_univ x) (Set.mem_univ y) (Nat.cast_injective (R := ℝ) (by linarith))
  · rcases hy with ⟨k, hk, rfl⟩; have hk' := Finset.mem_range.mp hk
    rcases h.surjOn (show k + 1 ∈ Set.Icc 1 m from ⟨by omega, by omega⟩) with ⟨x, _, hx⟩
    exact ⟨x, Set.mem_univ x, by dsimp only; rw [hx]; push_cast; ring⟩
  · rcases h.mapsTo (Set.mem_univ x) with ⟨k, hk, hkx⟩; have hk' := Finset.mem_range.mp hk
    have hfx : f x = k + 1 := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    exact ⟨by omega, by omega⟩
  · exact h.injOn (Set.mem_univ x) (Set.mem_univ y) (by simp only [hEq])
  · rcases hy with ⟨h1, hm⟩
    rcases h.surjOn ⟨y - 1, Finset.mem_range.mpr (by omega), rfl⟩ with ⟨x, _, hx⟩
    refine ⟨x, Set.mem_univ x, Nat.cast_injective (R := ℝ) ?_⟩
    have hsub : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
    dsimp only at hx; linarith

private theorem bijOn_comp_equiv' {α β γ : Type*} (e : α ≃ β) (f : β → γ) (S : Set γ) :
    Set.BijOn (f ∘ e) Set.univ S ↔ Set.BijOn f Set.univ S :=
  ⟨fun h ↦ ⟨fun b _ ↦ by simpa using h.mapsTo (Set.mem_univ (e.symm b)),
      fun _ _ _ _ hEq ↦ e.symm.injective
        (h.injOn (Set.mem_univ _) (Set.mem_univ _) (by simpa using hEq)),
      fun _ hy ↦ let ⟨a, _, ha⟩ := h.surjOn hy; ⟨e a, Set.mem_univ _, ha⟩⟩,
   fun h ↦ ⟨fun a _ ↦ h.mapsTo (Set.mem_univ (e a)),
      fun _ _ _ _ hEq ↦ e.injective (h.injOn (Set.mem_univ _) (Set.mem_univ _) hEq),
      fun _ hy ↦ let ⟨b, _, hb⟩ := h.surjOn hy; ⟨e.symm b, Set.mem_univ _, by simpa using hb⟩⟩⟩

private theorem even_card_vertexSupport_flipBit' {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    Even (vertexSupport (flipBit i x)).card ↔ ¬ Even (vertexSupport x).card := by
  cases hx : x i
  · rw [vertexSupport_flipBit_of_false hx, Finset.card_insert_of_notMem (by simp [hx]),
      Nat.even_add_one]
  · have hi : i ∈ vertexSupport x := by simp [hx]
    have hpos : 1 ≤ (vertexSupport x).card := Finset.one_le_card.mpr ⟨i, hi⟩
    rw [vertexSupport_flipBit_of_true hx, Finset.card_erase_of_mem hi]
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by omega,
      fun h ↦ let ⟨b, hb⟩ := Nat.not_even_iff_odd.mp h; ⟨b, by omega⟩⟩

private theorem coordHypercube_add_flipBit_of_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (a₀ : R) (b : Fin (n + 1) → R) (j : Fin n) (hbj : b j.succ = 0) (x : Fin n → Bool) :
    coordHypercube a₀ b x + coordHypercube a₀ b (flipBit j x) =
      2 * a₀ + ∑ k : Fin (n + 1), b k := by
  have hev : ∀ y : Fin n → Bool, Even (vertexSupport y).card →
      coordHypercube a₀ b y + coordHypercube a₀ b (flipBit j y) =
        2 * a₀ + ∑ k : Fin (n + 1), b k := fun y hy ↦ by
    have hodd : ¬ Even (vertexSupport (flipBit j y)).card := by
      rw [even_card_vertexSupport_flipBit']; exact not_not.mpr hy
    rw [coordHypercube_apply_even _ _ hy, coordHypercube_apply_odd _ _ hodd, Fin.sum_univ_succ]
    have hcompl := Finset.sum_add_sum_compl (vertexSupport y) (fun i ↦ b i.succ)
    have herase : ∑ i ∈ Finset.univ.erase j, b i.succ = ∑ i : Fin n, b i.succ := by
      simpa [hbj] using Finset.add_sum_erase Finset.univ (fun i ↦ b i.succ) (Finset.mem_univ j)
    cases hyj : y j
    · have hsupp : (vertexSupport (flipBit j y))ᶜ = (vertexSupport y)ᶜ.erase j := by
        rw [vertexSupport_flipBit_of_false hyj]; ext k; by_cases hkj : k = j <;> simp [hkj]
      have hsum : ∑ i ∈ vertexSupport y, b i.succ +
          ∑ i ∈ (vertexSupport y)ᶜ.erase j, b i.succ = ∑ i : Fin n, b i.succ := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦
          (Finset.mem_compl.mp (Finset.mem_of_mem_erase hk2)) hk1),
          show vertexSupport y ∪ (vertexSupport y)ᶜ.erase j = Finset.univ.erase j by
            ext k; by_cases hkj : k = j
            · subst hkj; simp [hyj]
            · simp [hkj], herase]
      rw [hsupp, ← hsum]; ring
    · have hsupp : (vertexSupport (flipBit j y))ᶜ = insert j (vertexSupport y)ᶜ := by
        rw [vertexSupport_flipBit_of_true hyj]; ext k; by_cases hkj : k = j <;> simp [hkj]
      rw [hsupp, Finset.sum_insert (by simp [hyj]), hbj, zero_add, ← hcompl]; ring
  by_cases hx : Even (vertexSupport x).card
  · exact hev x hx
  · rw [add_comm]; simpa [flipBit_flipBit] using
      hev (flipBit j x) ((even_card_vertexSupport_flipBit' j x).mpr hx)

private def localEvenSubset {n : ℕ} (x : Fin n → Bool) : Finset (Fin (n + 1)) :=
  if Even (vertexSupport x).card then (vertexSupport x).map (Fin.succEmb n)
  else insert 0 ((vertexSupport x)ᶜ.map (Fin.succEmb n))

private theorem even_card_localEvenSubset {n : ℕ} (hn : Even n) (x : Fin n → Bool) :
    Even (localEvenSubset x).card := by
  unfold localEvenSubset; split_ifs with h
  · simpa using h
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_compl,
      Fintype.card_fin]
    have hle : (vertexSupport x).card ≤ n := by simpa using Finset.card_le_univ (vertexSupport x)
    rcases hn with ⟨m, rfl⟩; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩; exact ⟨m - k, by omega⟩

private def evenCoordEquiv {n : ℕ} (hn : Even n) :
    (Fin n → Bool) ≃ {S : Finset (Fin (n + 1)) // Even S.card} where
  toFun x := ⟨localEvenSubset x, even_card_localEvenSubset hn x⟩
  invFun T := vertexOfSubset (Finset.univ.filter fun i : Fin n ↦
    if (0 : Fin (n + 1)) ∈ T.1 then i.succ ∉ T.1 else i.succ ∈ T.1)
  left_inv x := by
    apply (vertexEquivFinset n).injective; simp only [vertexEquivFinset_apply]
    by_cases h : Even (vertexSupport x).card <;>
      simp [localEvenSubset, h, Fin.succEmb, Finset.ext_iff]
  right_inv T := by
    apply Subtype.ext; dsimp only; by_cases h0 : (0 : Fin (n + 1)) ∈ T.1
    · simp only [h0, ↓reduceIte]
      set U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.succ ∉ T.1
      have hUc : Uᶜ.map (Fin.succEmb n) = T.1.erase 0 := by
        ext k; exact Fin.cases (by simp) (fun i ↦ by simp [U]) k
      have hodd_U : ¬ Even U.card := by
        have hcard_Uc : Uᶜ.card = T.1.card - 1 := by
          rw [← Finset.card_map (Fin.succEmb n), hUc, Finset.card_erase_of_mem h0]
        have hle : U.card ≤ n := by simpa using Finset.card_le_univ U
        have hcompl : U.card + Uᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin]; omega
        have hpos : 1 ≤ T.1.card := Finset.one_le_card.mpr ⟨0, h0⟩
        rcases hn with ⟨m, rfl⟩; rcases T.2 with ⟨k, hk⟩; rintro ⟨t, ht⟩; omega
      rw [localEvenSubset, vertexSupport_vertexOfSubset,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hodd_U), hUc, Finset.insert_erase h0]
    · simp only [h0, ↓reduceIte]
      set U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ T.1
      have hUmap : U.map (Fin.succEmb n) = T.1 := by
        ext k; exact Fin.cases (by simp [h0]) (fun i ↦ by simp [U]) k
      have hev_U : Even U.card := by rw [← Finset.card_map (Fin.succEmb n), hUmap]; exact T.2
      rw [localEvenSubset, vertexSupport_vertexOfSubset,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev_U h), hUmap]

private theorem coordHypercube_zero_eq_evenSubsetSums {n : ℕ} (hn : Even n)
    {R : Type*} [AddCommMonoid R] (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube 0 b x = evenSubsetSums b (evenCoordEquiv hn x) := by
  rw [evenSubsetSums_apply]; change coordHypercube 0 b x = ∑ k ∈ localEvenSubset x, b k
  by_cases h : Even (vertexSupport x).card
  · rw [coordHypercube_apply_even _ _ h, localEvenSubset,
      ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), zero_add, Finset.sum_map]; rfl
  · rw [coordHypercube_apply_odd _ _ h, localEvenSubset,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_add, Finset.sum_insert (by simp),
      Finset.sum_map]; rfl

private def oddCoordEquiv {n : ℕ} (hn : Odd n) :
    (Fin n → Bool) ≃ Bool × {S : Finset (Fin n) // Even S.card} where
  toFun x := if h : Even (vertexSupport x).card then (false, ⟨vertexSupport x, h⟩)
    else (true, ⟨(vertexSupport x)ᶜ, by
      rw [Finset.card_compl, Fintype.card_fin]
      have hle : (vertexSupport x).card ≤ n := by simpa using Finset.card_le_univ (vertexSupport x)
      rcases hn with ⟨m, rfl⟩; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
      exact ⟨m - k, by omega⟩⟩)
  invFun p := if p.1 then vertexOfSubset p.2.1ᶜ else vertexOfSubset p.2.1
  left_inv x := by dsimp only; by_cases h : Even (vertexSupport x).card <;> simp [h]
  right_inv p := by
    rcases p with ⟨flag, S⟩; cases flag
    · simp [S.2]
    · have hodd : ¬ Even (vertexSupport (vertexOfSubset S.1ᶜ)).card := by
        rw [vertexSupport_vertexOfSubset, Finset.card_compl, Fintype.card_fin]
        have hle : S.1.card ≤ n := by simpa using Finset.card_le_univ S.1
        rcases hn with ⟨m, rfl⟩; rcases S.2 with ⟨k, hk⟩; rintro ⟨t, ht⟩; omega
      simp only [↓reduceIte]; rw [dite_eq_right hodd]; simp

private theorem coordHypercube_zero_eq_oddTranslateSums {n : ℕ} (hn : Odd n)
    {R : Type*} [AddCommMonoid R] (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube 0 b x = oddTranslateSums (b 0) (fun i ↦ b i.succ) (oddCoordEquiv hn x) := by
  by_cases h : Even (vertexSupport x).card <;>
    simp [coordHypercube_apply_even, coordHypercube_apply_odd, oddCoordEquiv, h]

private theorem isGraphFaceMagicWith_of_iso {V W R : Type*} [AddCommMonoid R]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {A : W → R} {C : R}
    (hA : IsGraphFaceMagicWith H A C) : IsGraphFaceMagicWith G (A ∘ e) C := by
  rw [isGraphFaceMagicWith_iff] at hA ⊢
  intro v₀ v₁ v₂ v₃ hcyc
  rcases (isFourCycle_iff _ _ _ _ _).mp hcyc with
    ⟨h01, h02, h03, h12, h13, h23, ha01, ha12, ha23, ha30⟩
  exact hA (e v₀) (e v₁) (e v₂) (e v₃) ((isFourCycle_iff _ _ _ _ _).mpr
    ⟨e.injective.ne h01, e.injective.ne h02, e.injective.ne h03, e.injective.ne h12,
      e.injective.ne h13, e.injective.ne h23, e.map_rel_iff.mpr ha01, e.map_rel_iff.mpr ha12,
      e.map_rel_iff.mpr ha23, e.map_rel_iff.mpr ha30⟩)

private theorem isGraphMagicFaced_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {A : W → ℕ}
    (hA : IsGraphMagicFaced H A) : IsGraphMagicFaced G (A ∘ e) := by
  rcases (isGraphMagicFaced_iff H A).mp hA with ⟨hFM, hbij⟩
  rcases (isGraphFaceMagic_iff H A).mp hFM with ⟨C, hC⟩
  exact (isGraphMagicFaced_iff G (A ∘ e)).mpr
    ⟨(isGraphFaceMagic_iff _ _).mpr ⟨C, isGraphFaceMagicWith_of_iso e hC⟩,
      by rw [Fintype.card_congr e.toEquiv]; exact (bijOn_comp_equiv' e.toEquiv A _).mpr hbij⟩

private theorem hypercube_face_isFourCycle {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) H) (x : Fin n → Bool)
    {i j : Fin n} (hij : i ≠ j) :
    IsFourCycle H (φ.1 x) (φ.1 (flipBit i x)) (φ.1 (flipBit i (flipBit j x)))
      (φ.1 (flipBit j x)) := by
  refine (isFourCycle_iff _ _ _ _ _).mpr
    ⟨φ.2.ne (flipBit_ne_self i x).symm,
     φ.2.ne fun h ↦ by have := congrFun h i; simp [hij] at this,
     φ.2.ne (flipBit_ne_self j x).symm,
     φ.2.ne fun h ↦ by have := congrFun h j; simp [hij.symm] at this,
     φ.2.ne fun h ↦ by have := congrFun h i; simp [hij] at this,
     φ.2.ne (flipBit_ne_self i (flipBit j x)),
     φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, rfl⟩),
     φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, by simp [flipBit_comm]⟩),
     φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨i, by simp⟩),
     φ.1.map_rel (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, by simp⟩)⟩

private theorem isMagicFaced_of_graphEmbedding {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) H) {A : (Fin n → Bool) → ℕ}
    (hA : IsGraphMagicFaced H A) : IsMagicFaced (A ∘ φ.1) := by
  rcases (isGraphMagicFaced_iff H A).mp hA with ⟨hFM, hbij⟩
  rcases (isGraphFaceMagic_iff H A).mp hFM with ⟨C, hC⟩
  rw [card_vertex_eq] at hbij
  refine (isMagicFaced_iff _).mpr
    ⟨(isFaceMagic_iff _).mpr ⟨C, (isFaceMagicWith_iff _ _).mpr fun x i j hij ↦ ?_⟩,
      (bijOn_comp_equiv' (Equiv.ofBijective φ.1 (Finite.injective_iff_bijective.mp φ.2))
        A _).mpr hbij⟩
  have hsum := (isGraphFaceMagicWith_iff _ _ _).mp hC _ _ _ _ (hypercube_face_isFourCycle φ x hij)
  simp only [Function.comp_apply] at hsum ⊢; omega

private theorem isMagicFaced_of_isGraphMagicFaced_of_le {n : ℕ}
    {H : SimpleGraph (Fin n → Bool)} (hle : SimpleGraph.hypercubeGraph n ≤ H)
    {A : (Fin n → Bool) → ℕ} (hA : IsGraphMagicFaced H A) : IsMagicFaced A :=
  isMagicFaced_of_graphEmbedding ⟨SimpleGraph.Hom.ofLE hle, Function.injective_id⟩ hA

private def transHypercubeAut {n : ℕ} (v₀ : Fin n → Bool) :
    SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n :=
  SimpleGraph.hypercubeGraphPermFlip 1 v₀

private theorem transHypercubeAut_apply {n : ℕ} (v₀ x : Fin n → Bool) (i : Fin n) :
    transHypercubeAut v₀ x i = xor (x i) (v₀ i) := rfl

private theorem transHypercubeAut_invol {n : ℕ} (v₀ x : Fin n → Bool) :
    transHypercubeAut v₀ (transHypercubeAut v₀ x) = x :=
  funext fun i ↦ by simp [transHypercubeAut_apply]

private theorem transHypercubeAut_flipBit {n : ℕ} (v₀ : Fin n → Bool) (i : Fin n)
    (x : Fin n → Bool) :
    transHypercubeAut v₀ (flipBit i x) = flipBit i (transHypercubeAut v₀ x) := funext fun k ↦ by
  by_cases hki : k = i
  · subst hki; cases x k <;> cases v₀ k <;> simp [transHypercubeAut_apply]
  · simp [transHypercubeAut_apply, hki]

private theorem transHypercubeAut_antipode {n : ℕ} (v₀ x : Fin n → Bool) :
    transHypercubeAut v₀ (antipode x) = antipode (transHypercubeAut v₀ x) :=
  funext fun i ↦ by cases x i <;> cases v₀ i <;> simp [transHypercubeAut_apply]

private theorem transHypercubeAut_eq_foldedAut {n : ℕ} (v₀ : Fin n → Bool) :
    ∃ u : Multiplicative (Fin n → ZMod 2),
      ∀ x : Fin n → Bool,
        transHypercubeAut v₀ x = foldedAutGroupToGraphAut n (SemidirectProduct.inl u) x := by
  refine ⟨Multiplicative.ofAdd (fun i ↦ boolEquivZMod2 (v₀ i)), fun x ↦ funext fun i ↦ ?_⟩
  rw [foldedAutGroupToGraphAut_inl_apply, toAdd_ofAdd, transHypercubeAut_apply]
  cases v₀ i <;>
    simp only [Bool.bne_false, Bool.bne_true, boolEquivZMod2_false, boolEquivZMod2_true] <;>
    cases x i <;> decide

private def transFoldedAut {n : ℕ} (v₀ : Fin n → Bool) :
    foldedHypercubeGraph n ≃g foldedHypercubeGraph n where
  toEquiv := (transHypercubeAut v₀).toEquiv
  map_rel_iff' {x y} := by
    change (foldedHypercubeGraph n).Adj (transHypercubeAut v₀ x) (transHypercubeAut v₀ y) ↔ _
    simp only [foldedHypercubeGraph_adj, (transHypercubeAut v₀).map_rel_iff,
      (transHypercubeAut v₀).injective.ne_iff, ← transHypercubeAut_antipode,
      (transHypercubeAut v₀).injective.eq_iff]

private def transHierarchicalAut {n : ℕ} (j : Fin n) (v₀ : Fin n → Bool) :
    hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j where
  toEquiv := (transHypercubeAut v₀).toEquiv
  map_rel_iff' {x y} := by
    change (hierarchicalFoldedHypercubeGraph n j).Adj
      (transHypercubeAut v₀ x) (transHypercubeAut v₀ y) ↔ _
    simp only [hierarchicalFoldedHypercubeGraph_adj, (transHypercubeAut v₀).map_rel_iff,
      (transHypercubeAut v₀).injective.ne_iff]
    refine or_congr_right (and_congr_right fun _ ↦ ?_)
    exact and_congr ((by decide : ∀ a b c : Bool, xor a c = xor b c ↔ a = b) _ _ _)
      (forall_congr' fun k ↦ imp_congr_right fun _ ↦
        (by decide : ∀ a b c : Bool, xor a c = !xor b c ↔ a = !b) _ _ _)

private theorem isMagicFaced_comp_trans {n : ℕ} {A : (Fin n → Bool) → ℕ}
    (v₀ : Fin n → Bool) (hA : IsMagicFaced A) : IsMagicFaced (A ∘ transHypercubeAut v₀) := by
  rcases (isMagicFaced_iff A).mp hA with ⟨hFM, hbij⟩
  rcases (isFaceMagic_iff A).mp hFM with ⟨C, hC⟩
  refine (isMagicFaced_iff _).mpr
    ⟨(isFaceMagic_iff _).mpr ⟨C, (isFaceMagicWith_iff _ _).mpr fun x i j hij ↦ ?_⟩,
      (bijOn_comp_equiv' (transHypercubeAut v₀).toEquiv A _).mpr hbij⟩
  simp only [Function.comp_apply, transHypercubeAut_flipBit]
  exact (isFaceMagicWith_iff _ _).mp hC (transHypercubeAut v₀ x) i j hij

private theorem translate_to_one_coord {n : ℕ} {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃ (v₀ : Fin n → Bool) (b : Fin (n + 1) → ℝ),
      A v₀ = 1 ∧
      (∀ x : Fin n → Bool,
        ((A (transHypercubeAut v₀ x) : ℕ) : ℝ) - 1 = coordHypercube 0 b x) ∧
      Set.BijOn (coordHypercube 0 b) Set.univ
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ n) : Set ℕ)) := by
  rcases (isMagicFaced_bijOn hA).surjOn
    (⟨le_rfl, Nat.one_le_pow n 2 (by omega)⟩ : (1 : ℕ) ∈ Set.Icc 1 (2 ^ n)) with ⟨v₀, _, hv0⟩
  rcases (isMagicFaced_iff _).mp (isMagicFaced_comp_trans v₀ hA) with ⟨hFM, hbij'⟩
  rcases (isFaceMagic_iff _).mp hFM with ⟨C, hC⟩
  let A_R : (Fin n → Bool) → ℝ := fun x ↦ ((A (transHypercubeAut v₀ x) : ℕ) : ℝ) - 1
  have hFM_R : IsFaceMagicWith A_R ((C : ℝ) - 4) := (isFaceMagicWith_iff _ _).mpr fun x i j hij ↦ by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) ((isFaceMagicWith_iff _ _).mp hC x i j hij)
    simp only [Function.comp_apply, Nat.cast_add] at hcast; dsimp only [A_R]; linarith
  obtain ⟨a₀, b, hEq, _⟩ := exists_coordHypercube_of_isFaceMagicWith
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) hFM_R
  have ha0 : a₀ = 0 := by
    have h0 := congrFun hEq (fun _ ↦ false); rw [coordHypercube_const_false] at h0
    have htr0 : transHypercubeAut v₀ (fun _ ↦ false) = v₀ :=
      funext fun i ↦ by simp [transHypercubeAut_apply]
    simp only [A_R, htr0, hv0, Nat.cast_one, sub_self] at h0; exact h0.symm
  subst ha0
  exact ⟨v₀, b, hv0, fun x ↦ congrFun hEq x,
    hEq ▸ (bijOn_Icc_iff_sub_one_range (A ∘ transHypercubeAut v₀) (2 ^ n)).mp hbij'⟩

private theorem coord_isGraphFaceMagicWith_of_graphMagicFaced {n : ℕ} (hn2 : 2 ≤ n)
    {H : SimpleGraph (Fin n → Bool)} (hle : SimpleGraph.hypercubeGraph n ≤ H)
    {A : (Fin n → Bool) → ℕ} {v₀ : Fin n → Bool} {b : Fin (n + 1) → ℝ}
    (t : H ≃g H) (ht : ∀ x, t x = transHypercubeAut v₀ x) (hA : IsGraphMagicFaced H A)
    (hcoord : ∀ x, ((A (transHypercubeAut v₀ x) : ℕ) : ℝ) - 1 = coordHypercube 0 b x) :
    IsGraphFaceMagicWith H (coordHypercube 0 b) (4 * 0 + 2 * ∑ k : Fin (n + 1), b k) := by
  rcases (isGraphMagicFaced_iff H _).mp (isGraphMagicFaced_of_iso t hA) with ⟨hFM, _⟩
  rcases (isGraphFaceMagic_iff H _).mp hFM with ⟨C, hC⟩
  have hG_R : IsGraphFaceMagicWith H (coordHypercube 0 b) ((C : ℝ) - 4) :=
    (isGraphFaceMagicWith_iff _ _ _).mpr fun v₁ v₂ v₃ v₄ hcyc ↦ by
      have hcast := congrArg (Nat.cast : ℕ → ℝ)
        ((isGraphFaceMagicWith_iff _ _ _).mp hC v₁ v₂ v₃ v₄ hcyc)
      simp only [Function.comp_apply, Nat.cast_add, ht] at hcast
      linarith [hcoord v₁, hcoord v₂, hcoord v₃, hcoord v₄]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by simpa using congrArg Fin.val h
  have hs1 := (isGraphFaceMagicWith_iff _ _ _).mp hG_R _ _ _ _ (hypercube_face_isFourCycle
    (⟨SimpleGraph.Hom.ofLE hle, Function.injective_id⟩ :
      GraphEmbedding (SimpleGraph.hypercubeGraph n) H) (fun _ ↦ false) h01)
  have hs2 := (isFaceMagicWith_iff _ _).mp (coordHypercube_isFaceMagicWith (0 : ℝ) b)
    (fun _ ↦ false) ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  have hCeq : (C : ℝ) - 4 = 4 * 0 + 2 * ∑ k : Fin (n + 1), b k := by
    simp only [SimpleGraph.Hom.ofLE_apply] at hs1; linarith
  rwa [hCeq] at hG_R

private theorem image_otherCoord_eq_erase {n : ℕ} (j : Fin n) :
    Finset.univ.image (otherCoord j) = Finset.univ.erase j :=
  Finset.eq_of_subset_of_card_le
    (fun _ hk ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hk
      Finset.mem_erase.mpr ⟨hi ▸ otherCoord_ne j i, Finset.mem_univ _⟩)
    (by rw [Finset.card_image_of_injective _ (otherCoord_injective j),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin])

private theorem multiset_map_cons_otherCoord {n : ℕ} {α : Type*} (j : Fin n)
    (b : Fin (n + 1) → α) :
    Finset.univ.val.map b = b j.succ ::ₘ Finset.univ.val.map
      (Fin.cons (α := fun _ ↦ α) (b 0) (fun i : Fin (n - 1) ↦ b (otherCoord j i).succ)) := by
  have herase : (Finset.univ : Finset (Fin n)) =
      insert j (Finset.univ.map ⟨otherCoord j, otherCoord_injective j⟩) := by
    rw [Finset.map_eq_image, Function.Embedding.coeFn_mk, image_otherCoord_eq_erase,
      Finset.insert_erase (Finset.mem_univ j)]
  rw [multiset_map_fin_succ b, multiset_map_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [herase, Finset.insert_val_of_notMem (by simp [otherCoord_ne]), Multiset.map_cons,
    Finset.map_val, Multiset.map_map, Multiset.cons_swap]; rfl

private theorem coordHypercube_zero_slice_eq {n : ℕ} {R : Type*} [AddCommMonoid R]
    (b : Fin (n + 1) → R) (j : Fin n) (hbj : b j.succ = 0)
    {x : Fin n → Bool} (hxj : x j = false) :
    coordHypercube 0 b x = coordHypercube 0
      (Fin.cons (α := fun _ ↦ R) (b 0) (fun i : Fin (n - 1) ↦ b (otherCoord j i).succ))
      (splitCoordEquiv j x).2 := by
  let emb : Fin (n - 1) ↪ Fin n := ⟨otherCoord j, otherCoord_injective j⟩
  set y := (splitCoordEquiv j x).2
  have hy : ∀ i : Fin (n - 1), y i = x (otherCoord j i) := fun i ↦ by
    simp [y, splitCoordEquiv_apply_snd]
  have hmem : ∀ {k : Fin n}, k ≠ j → ∃ i : Fin (n - 1), otherCoord j i = k := fun hkj ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp (image_otherCoord_eq_erase j ▸
      Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩); ⟨i, hi⟩
  have hsupp : vertexSupport x = (vertexSupport y).map emb := by
    ext k; simp only [mem_vertexSupport, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun hxk ↦ let ⟨i, hi⟩ := hmem (fun h ↦ by subst h; simp [hxj] at hxk)
        ⟨i, by rw [hy i, hi]; exact hxk, hi⟩,
      fun ⟨i, hi, hk⟩ ↦ by rw [← hk, ← hy i]; exact hi⟩
  have hcompl : (vertexSupport x)ᶜ = insert j ((vertexSupport y)ᶜ.map emb) := by
    ext k; simp only [Finset.mem_compl, mem_vertexSupport, Finset.mem_insert, Finset.mem_map,
      emb, Function.Embedding.coeFn_mk]
    refine ⟨fun hxk ↦ if hkj : k = j then Or.inl hkj else
        let ⟨i, hi⟩ := hmem hkj; Or.inr ⟨i, by rw [hy i, hi]; exact hxk, hi⟩, ?_⟩
    rintro (rfl | ⟨i, hi, rfl⟩)
    · simp [hxj]
    · rw [← hy i]; exact hi
  have hcard : (vertexSupport x).card = (vertexSupport y).card := by rw [hsupp, Finset.card_map]
  by_cases he : Even (vertexSupport y).card
  · rw [coordHypercube_apply_even _ _ (hcard.symm ▸ he), coordHypercube_apply_even _ _ he,
      hsupp, Finset.sum_map]; simp [emb]
  · rw [coordHypercube_apply_odd _ _ (hcard.symm ▸ he), coordHypercube_apply_odd _ _ he, hcompl,
      Finset.sum_insert (by simp [emb, otherCoord_ne]), hbj, zero_add, Finset.sum_map]; simp [emb]

/-! ### Canonical magic-faced hypercubes -/

/-- Canonical associative magic-faced hypercube in even dimension `n`, with coordinates
`a₀ = 1`, `b 0 = 0`, and `b i.succ = 2 ^ i.1`. -/
def stdEvenMagicFaced (n : ℕ) : (Fin n → Bool) → ℕ :=
  coordHypercube 1 (Fin.cons 0 (fun i : Fin n ↦ 2 ^ i.1))

theorem stdEvenMagicFaced_def (n : ℕ) :
    stdEvenMagicFaced n = coordHypercube 1 (Fin.cons 0 (fun i : Fin n ↦ 2 ^ i.1)) := by
  rfl

/-- Canonical magic-faced hypercube in odd dimension `n` with distinguished direction `j`, given
by `a₀ = 1`, `b 0 = 2 ^ j.1`, `b j.succ = 0`, and `b i.succ = 2 ^ i.1` for `i ≠ j`. -/
def stdOddMagicFaced (n : ℕ) (j : Fin n) : (Fin n → Bool) → ℕ :=
  coordHypercube 1 (Fin.cons (2 ^ j.1) (fun i : Fin n ↦ if i = j then 0 else 2 ^ i.1))

theorem stdOddMagicFaced_def (n : ℕ) (j : Fin n) :
    stdOddMagicFaced n j =
      coordHypercube 1 (Fin.cons (2 ^ j.1) (fun i : Fin n ↦ if i = j then 0 else 2 ^ i.1)) := by
  rfl

private theorem stdEvenMagicFaced_sub_one_real (n : ℕ) (x : Fin n → Bool) :
    ((stdEvenMagicFaced n x : ℕ) : ℝ) - 1 =
      coordHypercube 0 (Fin.cons (α := fun _ ↦ ℝ) 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)) x := by
  let bN : Fin (n + 1) → ℕ := Fin.cons 0 (fun i : Fin n ↦ 2 ^ i.1)
  change ((coordHypercube 1 bN x : ℕ) : ℝ) - 1 = _
  rw [natCast_coordHypercube, coordHypercube_add_const, Nat.cast_one, add_sub_cancel_left]
  congr 1; funext k; exact Fin.cases (by simp [bN]) (fun i ↦ by simp [bN]) k

private theorem stdOddMagicFaced_sub_one_real (n : ℕ) (j : Fin n) (x : Fin n → Bool) :
    ((stdOddMagicFaced n j x : ℕ) : ℝ) - 1 = coordHypercube 0
      (Fin.cons (α := fun _ ↦ ℝ) ((2 : ℝ) ^ j.1)
        (fun i : Fin n ↦ if i = j then 0 else (2 : ℝ) ^ i.1)) x := by
  let bN : Fin (n + 1) → ℕ := Fin.cons (2 ^ j.1) (fun i : Fin n ↦ if i = j then 0 else 2 ^ i.1)
  change ((coordHypercube 1 bN x : ℕ) : ℝ) - 1 = _
  rw [natCast_coordHypercube, coordHypercube_add_const, Nat.cast_one, add_sub_cancel_left]
  congr 1; funext k
  exact Fin.cases (by simp [bN]) (fun i ↦ by by_cases hij : i = j <;> simp [bN, hij]) k

private theorem stdOdd_b_multiset (n : ℕ) (j : Fin n) :
    Finset.univ.val.map
        (Fin.cons (α := fun _ ↦ ℝ) ((2 : ℝ) ^ j.1)
          (fun i : Fin n ↦ if i = j then 0 else (2 : ℝ) ^ i.1)) =
      0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) := by
  let bR : Fin (n + 1) → ℝ :=
    Fin.cons ((2 : ℝ) ^ j.1) (fun i : Fin n ↦ if i = j then 0 else (2 : ℝ) ^ i.1)
  let b0 : Fin (n + 1) → ℝ := Fin.cons 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)
  have hperm : Finset.univ.val.map bR = Finset.univ.val.map b0 :=
    (multiset_map_eq_iff_perm bR b0).mpr ⟨Equiv.swap 0 j.succ, fun k ↦
      Fin.cases (by simp [bR, b0]) (fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [bR, b0]
        · simp [bR, b0, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
            (fun h ↦ hij (Fin.succ_injective _ h)), hij]) k⟩
  rw [hperm, multiset_map_fin_succ b0, range_val_eq_fin_val n, Multiset.map_map]; rfl

/-- In even dimension, `stdEvenMagicFaced n` is magic-faced. -/
theorem stdEvenMagicFaced_isMagicFaced {n : ℕ} (hn : Even n) :
    IsMagicFaced (stdEvenMagicFaced n) := by
  refine (isMagicFaced_iff _).mpr ⟨coordHypercube_isFaceMagic 1 _, ?_⟩
  rw [bijOn_Icc_iff_sub_one_range]
  let bR : Fin (n + 1) → ℝ := Fin.cons 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)
  rw [show (fun x : Fin n → Bool ↦ (stdEvenMagicFaced n x : ℝ) - 1) =
        evenSubsetSums bR ∘ evenCoordEquiv hn from funext fun x ↦ by
          rw [stdEvenMagicFaced_sub_one_real, coordHypercube_zero_eq_evenSubsetSums hn]; rfl,
    bijOn_comp_equiv', ← bijOn_comp_equiv' (evenSubsetsEquiv n),
    show evenSubsetSums bR ∘ evenSubsetsEquiv n =
        allSubsetSums (fun i : Fin n ↦ (2 : ℝ) ^ i.1) from funext fun T ↦ by
          simpa [bR] using evenSubsetsEquiv_sum_of_zero bR rfl T,
    subsetSums_eq_range_iff, range_val_eq_fin_val n, Multiset.map_map]; rfl

/-- In even dimension, `stdEvenMagicFaced n` is a magic-faced folded hypercube. -/
theorem stdEvenMagicFaced_isGraphMagicFaced {n : ℕ} (hn : Even n) :
    IsGraphMagicFaced (foldedHypercubeGraph n) (stdEvenMagicFaced n) :=
  (isGraphMagicFaced_iff _ _).mpr
    ⟨(isGraphFaceMagic_iff _ _).mpr
      ⟨_, coordHypercube_isGraphFaceMagicWith_foldedHypercubeGraph hn 1 _⟩,
      card_vertex_eq n ▸ isMagicFaced_bijOn (stdEvenMagicFaced_isMagicFaced hn)⟩

/-- In even dimension, `stdEvenMagicFaced n` is associative. -/
theorem stdEvenMagicFaced_isAssociative {n : ℕ} (hn : Even n) :
    IsAssociative (stdEvenMagicFaced n) := by
  refine (isAssociative_iff _).mpr ⟨2 ^ n + 1, (isAssociativeWith_iff _ _).mpr fun x ↦ ?_⟩
  rw [stdEvenMagicFaced, coordHypercube_add_antipode_even hn]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, add_zero, ite_self, mul_one,
    sum_fin_pow_two_nat]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega); omega

/-- Every pair of vertices of `stdOddMagicFaced n j` adjacent along direction `j` sums to
`2 ^ n + 1`. -/
theorem stdOddMagicFaced_add_flipBit {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    stdOddMagicFaced n j x + stdOddMagicFaced n j (flipBit j x) = 2 ^ n + 1 := by
  rw [stdOddMagicFaced, coordHypercube_add_flipBit_of_zero 1 _ j (by simp), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_one]
  have hsum : 2 ^ j.1 + ∑ i : Fin n, (if i = j then 0 else 2 ^ i.1) = ∑ i : Fin n, 2 ^ i.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ 2 ^ i.1) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ if i = j then 0 else 2 ^ i.1)
        (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hsum, sum_fin_pow_two_nat]; have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega); omega

/-- In odd dimension, `stdOddMagicFaced n j` is magic-faced. -/
theorem stdOddMagicFaced_isMagicFaced {n : ℕ} (hn : Odd n) (j : Fin n) :
    IsMagicFaced (stdOddMagicFaced n j) := by
  refine (isMagicFaced_iff _).mpr ⟨coordHypercube_isFaceMagic 1 _, ?_⟩
  rw [bijOn_Icc_iff_sub_one_range]
  let bR : Fin (n + 1) → ℝ :=
    Fin.cons ((2 : ℝ) ^ j.1) (fun i : Fin n ↦ if i = j then 0 else (2 : ℝ) ^ i.1)
  rw [show (fun x : Fin n → Bool ↦ (stdOddMagicFaced n j x : ℝ) - 1) =
        oddTranslateSums (bR 0) (fun i ↦ bR i.succ) ∘ oddCoordEquiv hn from funext fun x ↦ by
          rw [stdOddMagicFaced_sub_one_real, coordHypercube_zero_eq_oddTranslateSums hn]; rfl,
    bijOn_comp_equiv']
  by_cases hn1 : n = 1
  · subst hn1; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    exact (oddTranslateSums_eq_range_one _ _).mpr (by simp [bR])
  · refine (oddTranslateSums_eq_range_three_or_ge_five (by rcases hn with ⟨k, rfl⟩; omega) _ _).mpr
      ⟨by simp [bR], by rw [← multiset_map_fin_succ bR]; exact stdOdd_b_multiset n j⟩

/-- In odd dimension, `stdOddMagicFaced n j` is a magic-faced hierarchical folded hypercube in
direction `j`. -/
theorem stdOddMagicFaced_isGraphMagicFaced {n : ℕ} (hn : Odd n) (j : Fin n) :
    IsGraphMagicFaced (hierarchicalFoldedHypercubeGraph n j) (stdOddMagicFaced n j) :=
  (isGraphMagicFaced_iff _ _).mpr
    ⟨(isGraphFaceMagic_iff _ _).mpr
      ⟨_, isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_of_odd hn 1 _ j (by simp)⟩,
      card_vertex_eq n ▸ isMagicFaced_bijOn (stdOddMagicFaced_isMagicFaced hn j)⟩

/-! ### Face-magic constant (Figure `mfh` caption) -/

/-- For `n ≤ 1`, there are no $2 \times 2$ faces, so `IsFaceMagicWith A C` holds vacuously for
every constant `C`. -/
theorem isFaceMagicWith_of_le_one {n : ℕ} (hn : n ≤ 1) {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (C : R) : IsFaceMagicWith A C := by
  rw [isFaceMagicWith_iff]
  exact fun _ i j hij ↦ absurd (Fin.ext (by omega)) hij

/-- For `2 ≤ n`, any face-magic constant `C` of a magic-faced hypercube equals `2 * (2 ^ n + 1)`.
-/
theorem isFaceMagicWith_const_eq_of_isMagicFaced {n : ℕ} (hn : 2 ≤ n) {A : (Fin n → Bool) → ℕ}
    (hA : IsMagicFaced A) {C : ℕ} (hC : IsFaceMagicWith A C) : C = 2 * (2 ^ n + 1) := by
  have hbij := isMagicFaced_bijOn hA
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hsumC : ∑ x : Fin n → Bool,
      (A x + A (flipBit i₀ x) + A (flipBit j₀ x) + A (flipBit i₀ (flipBit j₀ x))) =
      2 ^ n * C := by
    calc ∑ x : Fin n → Bool,
          (A x + A (flipBit i₀ x) + A (flipBit j₀ x) + A (flipBit i₀ (flipBit j₀ x)))
        = ∑ _x : Fin n → Bool, C :=
            Finset.sum_congr rfl fun x _ ↦ (isFaceMagicWith_iff A C).mp hC x i₀ j₀ hij
      _ = 2 ^ n * C := by simp
  let e₁ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flipBit i₀, flipBit i₀, flipBit_flipBit i₀, flipBit_flipBit i₀⟩
  let e₂ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flipBit j₀, flipBit j₀, flipBit_flipBit j₀, flipBit_flipBit j₀⟩
  have hsumA : ∑ x : Fin n → Bool,
      (A x + A (flipBit i₀ x) + A (flipBit j₀ x) + A (flipBit i₀ (flipBit j₀ x))) =
      4 * ∑ x : Fin n → Bool, A x := by
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ x : Fin n → Bool, A (flipBit i₀ x) = ∑ x : Fin n → Bool, A x :=
      Equiv.sum_comp e₁ A
    have h2 : ∑ x : Fin n → Bool, A (flipBit j₀ x) = ∑ x : Fin n → Bool, A x :=
      Equiv.sum_comp e₂ A
    have h12 : ∑ x : Fin n → Bool, A (flipBit i₀ (flipBit j₀ x)) = ∑ x : Fin n → Bool, A x :=
      Equiv.sum_comp (e₂.trans e₁) A
    rw [h1, h2, h12]; ring
  have hsum_Icc : ∑ x : Fin n → Bool, A x = ∑ k ∈ Finset.Icc 1 (2 ^ n), k :=
    Finset.sum_bij (fun x _ ↦ A x)
      (fun x _ ↦ Finset.mem_Icc.mpr (hbij.mapsTo (Set.mem_univ x)))
      (fun x _ y _ h ↦ hbij.injOn (Set.mem_univ x) (Set.mem_univ y) h)
      (fun k hk ↦
        let ⟨x, _, hx⟩ := hbij.surjOn (Finset.mem_Icc.mp hk)
        ⟨x, Finset.mem_univ x, hx⟩)
      (fun _ _ ↦ rfl)
  have htri : ∀ m : ℕ, 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega)]; linarith [ih]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity : 2 ^ n ≠ 0))
  calc 2 ^ n * C = 4 * ∑ x : Fin n → Bool, A x := hsumC.symm.trans hsumA
    _ = 2 * (2 * ∑ k ∈ Finset.Icc 1 (2 ^ n), k) := by rw [hsum_Icc]; ring
    _ = 2 * (2 ^ n * (2 ^ n + 1)) := by rw [htri (2 ^ n)]
    _ = 2 ^ n * (2 * (2 ^ n + 1)) := by ring

/-- Figure `mfh` caption constant: for `2 ≤ n`, every $2 \times 2$ face of a magic-faced hypercube
of dimension `n` sums to `2 * (2 ^ n + 1)` (giving `18` for `n = 3` and `34` for `n = 4`; for
`n = 0, 1`, `IsFaceMagicWith` holds vacuously by `isFaceMagicWith_of_le_one`). -/
theorem isMagicFaced_face_const {n : ℕ} (hn : 2 ≤ n) {A : (Fin n → Bool) → ℕ}
    (hA : IsMagicFaced A) : IsFaceMagicWith A (2 * (2 ^ n + 1)) := by
  rcases (isFaceMagic_iff A).mp ((isMagicFaced_iff A).mp hA).1 with ⟨C, hC⟩
  rwa [isFaceMagicWith_const_eq_of_isMagicFaced hn hA hC] at hC

/-! ### Core orbit classification for even and odd dimensions -/

private theorem isMagicFaced_zero_eq {A : (Fin 0 → Bool) → ℕ} (hA : IsMagicFaced A)
    (x : Fin 0 → Bool) : A x = stdEvenMagicFaced 0 x := by
  have hx : x = fun _ ↦ false := Subsingleton.elim _ _
  subst hx
  have h1 := (isMagicFaced_bijOn hA).mapsTo (Set.mem_univ (fun _ ↦ false))
  rw [stdEvenMagicFaced, coordHypercube_const_false]
  simp only [Set.mem_Icc, pow_zero] at h1; omega

private theorem exists_foldedAut_of_isMagicFaced_even {n : ℕ} (hn : Even n)
    {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃ g : FoldedAutGroup n, A = stdEvenMagicFaced n ∘ foldedAutGroupToGraphAut n g := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨1, funext fun x ↦ by
      rw [Function.comp_apply, Subsingleton.elim (foldedAutGroupToGraphAut 0 1 x) x]
      exact isMagicFaced_zero_eq hA x⟩
  · rcases translate_to_one_coord hA with ⟨v₀, b, _, hcoord, hbij⟩
    rcases (evenSubsetSums_eq_range_two_or_ge_four_iff_perm
        (by rcases hn with ⟨m, rfl⟩; omega) b).mp (by
      rw [← bijOn_comp_equiv' (evenCoordEquiv hn),
        show evenSubsetSums b ∘ evenCoordEquiv hn = coordHypercube 0 b from
          funext fun x ↦ (coordHypercube_zero_eq_evenSubsetSums hn b x).symm]
      exact hbij) with ⟨σ, hσ0, hσs⟩
    let bStd : Fin (n + 1) → ℝ := Fin.cons 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)
    have hb_eq : b = bStd ∘ σ.symm := funext fun k ↦ by
      have hk : b (σ (σ.symm k)) = bStd (σ.symm k) :=
        Fin.cases (by simpa [bStd] using hσ0) (fun i ↦ by simpa [bStd] using hσs i) (σ.symm k)
      simpa using hk
    rcases transHypercubeAut_eq_foldedAut v₀ with ⟨u, hu⟩
    let g : FoldedAutGroup n := SemidirectProduct.inr σ.symm * SemidirectProduct.inl u
    refine ⟨g, funext fun x ↦ Nat.cast_injective (R := ℝ) ?_⟩
    have h1 := hcoord (transHypercubeAut v₀ x)
    rw [transHypercubeAut_invol, hb_eq,
      ← coordHypercube_comp_foldedAut_perm hn 0 bStd σ.symm (transHypercubeAut v₀ x)] at h1
    have hact : foldedAutGroupToGraphAut n g x =
        foldedAutGroupToGraphAut n (SemidirectProduct.inr σ.symm) (transHypercubeAut v₀ x) := by
      simp only [g, map_mul, RelIso.mul_apply, hu]
    have hstd := stdEvenMagicFaced_sub_one_real n (foldedAutGroupToGraphAut n g x)
    rw [hact] at hstd; simp only [Function.comp_apply, hact]; dsimp only [bStd] at h1; linarith

private theorem exists_hierarchicalAut_of_coord_odd {n : ℕ} (hn : Odd n)
    {A : (Fin n → Bool) → ℕ} {v₀ : Fin n → Bool} {b : Fin (n + 1) → ℝ} (j : Fin n)
    (hcoord : ∀ x : Fin n → Bool,
      ((A (transHypercubeAut v₀ x) : ℕ) : ℝ) - 1 = coordHypercube 0 b x)
    (hbj : b j.succ = 0)
    (hmap : Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k)) :
    (∀ x : Fin n → Bool, A x + A (flipBit j x) = 2 ^ n + 1) ∧
    ∃ ψ : hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j,
      A = stdOddMagicFaced n j ∘ ψ := by
  have hm_even : Even (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  let bStd : Fin (n + 1) → ℝ :=
    Fin.cons ((2 : ℝ) ^ j.1) (fun i : Fin n ↦ if i = j then 0 else (2 : ℝ) ^ i.1)
  have hStd_j : bStd j.succ = 0 := by simp [bStd]
  let c : Fin (n - 1 + 1) → ℝ := Fin.cons (b 0) (fun i ↦ b (otherCoord j i).succ)
  let cStd : Fin (n - 1 + 1) → ℝ := Fin.cons (bStd 0) (fun i ↦ bStd (otherCoord j i).succ)
  have hc_map : Finset.univ.val.map c = Finset.univ.val.map cStd := by
    have h1 := multiset_map_cons_otherCoord j b; rw [hbj] at h1
    have h2 := multiset_map_cons_otherCoord j bStd; rw [hStd_j] at h2
    exact (Multiset.cons_inj_right (0 : ℝ)).mp
      (h1.symm.trans (hmap.trans ((stdOdd_b_multiset n j).symm.trans h2)))
  rcases (multiset_map_eq_iff_perm cStd c).mp hc_map.symm with ⟨σ, hσ⟩
  let φ_m := foldedAutGroupToGraphAut (n - 1) (SemidirectProduct.inr σ)
  let boxAut : ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) ≃g
      ((⊤ : SimpleGraph Bool) □ foldedHypercubeGraph (n - 1)) :=
    ⟨⟨fun p ↦ (p.1, φ_m p.2), fun p ↦ (p.1, φ_m.symm p.2),
      fun ⟨_, _⟩ ↦ Prod.ext rfl (φ_m.symm_apply_apply _),
      fun ⟨_, _⟩ ↦ Prod.ext rfl (φ_m.apply_symm_apply _)⟩,
      by simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj, Equiv.coe_fn_mk,
        φ_m.map_rel_iff, φ_m.injective.eq_iff, ne_eq, implies_true]⟩
  let ψ_perm := (hierarchicalFoldedIsoBoxProd j).trans
    (boxAut.trans (hierarchicalFoldedIsoBoxProd j).symm)
  have hψ_split : ∀ x,
      splitCoordEquiv j (ψ_perm x) = (x j, φ_m (splitCoordEquiv j x).2) := fun x ↦ by
    rw [← hierarchicalFoldedIsoBoxProd_apply]
    simp only [ψ_perm, RelIso.trans_apply, RelIso.apply_symm_apply,
      hierarchicalFoldedIsoBoxProd_apply]
    change ((splitCoordEquiv j x).1, φ_m (splitCoordEquiv j x).2) = _
    rw [splitCoordEquiv_apply_fst]
  have hψ_j : ∀ x, (ψ_perm x) j = x j := fun x ↦ by
    simpa [splitCoordEquiv_apply_fst] using congrArg Prod.fst (hψ_split x)
  have hψ_flip : ∀ x, ψ_perm (flipBit j x) = flipBit j (ψ_perm x) := fun x ↦ by
    apply (splitCoordEquiv j).injective; rw [hψ_split]
    have hfl1 : (splitCoordEquiv j (flipBit j x)).2 = (splitCoordEquiv j x).2 :=
      funext fun i ↦ by simp [otherCoord_ne]
    have hfl2 : splitCoordEquiv j (flipBit j (ψ_perm x)) =
        (!(ψ_perm x j), (splitCoordEquiv j (ψ_perm x)).2) := by ext <;> simp [otherCoord_ne]
    rw [hfl2, hfl1, hψ_j, congrArg Prod.snd (hψ_split x), flipBit_apply_same]
  have hsum_b : ∑ k : Fin (n + 1), b k = (2 : ℝ) ^ n - 1 := by
    have h1 := congrArg Multiset.sum hmap; simp only [Multiset.sum_cons, zero_add] at h1
    change ∑ k : Fin (n + 1), b k = _ at h1; rw [range_val_eq_fin_val n, Multiset.map_map] at h1
    change ∑ k : Fin (n + 1), b k = ∑ i : Fin n, (2 : ℝ) ^ i.1 at h1; rw [h1, sum_fin_pow_two_real]
  have hA'_flip : ∀ x,
      A (transHypercubeAut v₀ x) + A (transHypercubeAut v₀ (flipBit j x)) = 2 ^ n + 1 := fun x ↦ by
    apply Nat.cast_injective (R := ℝ)
    have hadd := coordHypercube_add_flipBit_of_zero 0 b j hbj x; rw [hsum_b] at hadd
    push_cast; linarith [hcoord x, hcoord (flipBit j x)]
  have hA'_eq : ∀ x, A (transHypercubeAut v₀ x) = stdOddMagicFaced n j (ψ_perm x) := by
    have hfalse : ∀ x, x j = false →
        A (transHypercubeAut v₀ x) = stdOddMagicFaced n j (ψ_perm x) := fun x hxj ↦ by
      apply Nat.cast_injective (R := ℝ)
      have h1 := hcoord x; rw [coordHypercube_zero_slice_eq b j hbj hxj] at h1
      change ((A (transHypercubeAut v₀ x) : ℕ) : ℝ) - 1 =
        coordHypercube 0 c (splitCoordEquiv j x).2 at h1
      rw [show c = cStd ∘ σ from funext fun k ↦ (hσ k).symm,
        ← coordHypercube_comp_foldedAut_perm hm_even 0 cStd σ] at h1
      have h2 := coordHypercube_zero_slice_eq bStd j hStd_j ((hψ_j x).trans hxj)
      rw [congrArg Prod.snd (hψ_split x)] at h2
      have hstd := stdOddMagicFaced_sub_one_real n j (ψ_perm x); linarith
    intro x; cases hxj : x j
    · exact hfalse x hxj
    · have hf := hfalse (flipBit j x) (by simp [hxj]); rw [hψ_flip] at hf
      have := hA'_flip x; have := stdOddMagicFaced_add_flipBit j (ψ_perm x); omega
  refine ⟨fun x ↦ by
      have h := hA'_flip (transHypercubeAut v₀ x)
      rwa [transHypercubeAut_invol, transHypercubeAut_flipBit, transHypercubeAut_invol] at h,
    (transHierarchicalAut j v₀).trans ψ_perm, funext fun x ↦ ?_⟩
  change A x = stdOddMagicFaced n j (ψ_perm (transHypercubeAut v₀ x))
  rw [← hA'_eq (transHypercubeAut v₀ x), transHypercubeAut_invol]

private theorem odd_one_dir_and_aut {A : (Fin 1 → Bool) → ℕ} (hA : IsMagicFaced A) (j : Fin 1) :
    (∀ x : Fin 1 → Bool, A x + A (flipBit j x) = 2 ^ 1 + 1) ∧
    ∃ ψ : hierarchicalFoldedHypercubeGraph 1 j ≃g hierarchicalFoldedHypercubeGraph 1 j,
      A = stdOddMagicFaced 1 j ∘ ψ := by
  have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
  rcases (isMagicFaced_bijOn hA).surjOn (⟨by omega, by omega⟩ : (1 : ℕ) ∈ Set.Icc 1 (2 ^ 1)) with
    ⟨v₀, _, hv0⟩
  have hval : ∀ y : Fin 1 → Bool, A y = 1 ∨ A y = 2 := fun y ↦ by
    have hm := (isMagicFaced_bijOn hA).mapsTo (Set.mem_univ y)
    simp only [Set.mem_Icc, pow_one] at hm; omega
  have hstd0 : stdOddMagicFaced 1 0 (fun _ ↦ false) = 1 := by
    rw [stdOddMagicFaced, coordHypercube_const_false]
  have hstd1 : stdOddMagicFaced 1 0 (fun _ ↦ true) = 2 := by
    have hfl := stdOddMagicFaced_add_flipBit (0 : Fin 1) (fun _ ↦ false)
    rw [hstd0, show flipBit (0 : Fin 1) (fun _ ↦ false) = fun _ ↦ true from
      funext fun i ↦ by rw [Subsingleton.elim i 0]; simp] at hfl; omega
  refine ⟨fun x ↦ by
      have hne : A x ≠ A (flipBit 0 x) := fun h ↦
        flipBit_ne_self 0 x (isMagicFaced_injective hA h.symm)
      rcases hval x with _ | _ <;> rcases hval (flipBit 0 x) with _ | _ <;> omega,
    transHierarchicalAut 0 v₀, funext fun x ↦ ?_⟩
  change A x = stdOddMagicFaced 1 0 (transHypercubeAut v₀ x)
  by_cases hxv : x = v₀
  · subst hxv; rw [show transHypercubeAut x x = fun _ ↦ false from
      funext fun i ↦ by simp [transHypercubeAut_apply], hstd0, hv0]
  · rw [show transHypercubeAut v₀ x = fun _ ↦ true from funext fun i ↦ by
        have hxi : x i ≠ v₀ i := fun hEq ↦ hxv (funext fun k ↦ Subsingleton.elim k i ▸ hEq)
        cases hxa : x i <;> cases hva : v₀ i <;> simp_all [transHypercubeAut_apply], hstd1]
    exact (hval x).resolve_left fun hx1 ↦ hxv (isMagicFaced_injective hA (hx1.trans hv0.symm))

private theorem odd_coord_multiset_of_isMagicFaced {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃ (v₀ : Fin n → Bool) (b : Fin (n + 1) → ℝ),
      (∀ x, ((A (transHypercubeAut v₀ x) : ℕ) : ℝ) - 1 = coordHypercube 0 b x) ∧
      b 0 ≠ 0 ∧
      Finset.univ.val.map b = 0 ::ₘ (Finset.range n).val.map (fun k ↦ (2 : ℝ) ^ k) := by
  rcases translate_to_one_coord hA with ⟨v₀, b, _, hcoord, hbij⟩
  rcases oddTranslateSums_eq_range_of_odd hn hn3 (b 0) (fun i ↦ b i.succ) (by
    rw [← bijOn_comp_equiv' (oddCoordEquiv hn),
      show oddTranslateSums (b 0) (fun i ↦ b i.succ) ∘ oddCoordEquiv hn = coordHypercube 0 b from
        funext fun x ↦ (coordHypercube_zero_eq_oddTranslateSums hn b x).symm]
    exact hbij) with ⟨hb0_ne, hmap_cons⟩
  exact ⟨v₀, b, hcoord, hb0_ne, by rw [multiset_map_fin_succ b]; exact hmap_cons⟩

private theorem exists_dir_and_aut_of_isMagicFaced_odd {n : ℕ} (hn : Odd n)
    {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃ j : Fin n,
      (∀ x : Fin n → Bool, A x + A (flipBit j x) = 2 ^ n + 1) ∧
      ∃ ψ : hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j,
        A = stdOddMagicFaced n j ∘ ψ := by
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨0, odd_one_dir_and_aut hA 0⟩
  · rcases odd_coord_multiset_of_isMagicFaced hn (by rcases hn with ⟨k, rfl⟩; omega) hA with
      ⟨v₀, b, hcoord, hb0_ne, hmap⟩
    have h0mem : (0 : ℝ) ∈ Finset.univ.val.map (fun i : Fin n ↦ b i.succ) := by
      have h := hmap; rw [multiset_map_fin_succ b] at h
      exact (Multiset.mem_cons.mp (by rw [h]; simp)).resolve_left hb0_ne.symm
    rcases Multiset.mem_map.mp h0mem with ⟨j, _, hbj⟩
    exact ⟨j, exists_hierarchicalAut_of_coord_odd hn j hcoord hbj hmap⟩

private theorem hierarchical_dir_and_aut_of_graphMagicFaced {n : ℕ} (hn : Odd n) (j₀ : Fin n)
    {B : (Fin n → Bool) → ℕ} (hB : IsGraphMagicFaced (hierarchicalFoldedHypercubeGraph n j₀) B) :
    (∀ x : Fin n → Bool, B x + B (flipBit j₀ x) = 2 ^ n + 1) ∧
    ∃ ψ : hierarchicalFoldedHypercubeGraph n j₀ ≃g hierarchicalFoldedHypercubeGraph n j₀,
      B = stdOddMagicFaced n j₀ ∘ ψ := by
  have hMF := isMagicFaced_of_isGraphMagicFaced_of_le
    (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j₀) hB
  by_cases hn1 : n = 1
  · subst hn1; exact odd_one_dir_and_aut hMF j₀
  · have hn3 : 3 ≤ n := by rcases hn with ⟨k, rfl⟩; omega
    rcases odd_coord_multiset_of_isMagicFaced hn hn3 hMF with ⟨v₀, b, hcoord, _, hmap⟩
    have hG_R := coord_isGraphFaceMagicWith_of_graphMagicFaced (by omega)
      (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j₀) (transHierarchicalAut j₀ v₀)
      (fun _ ↦ rfl) hB hcoord
    have hbj0 : b j₀.succ = 0 :=
      coordHypercube_b_eq_zero_of_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph
        hn hn3 (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) 0 b j₀ hG_R
    exact exists_hierarchicalAut_of_coord_odd hn j₀ hcoord hbj0 hmap

/-! ### Theorem `thm:folded`: automatic folded and hierarchical-folded structures -/

/-- Theorem `thm:folded` (even dimension): every magic-faced hypercube of even dimension is
automatically a magic-faced folded hypercube. -/
theorem isGraphMagicFaced_folded_of_isMagicFaced {n : ℕ} (hn : Even n)
    {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    IsGraphMagicFaced (foldedHypercubeGraph n) A := by
  rcases exists_foldedAut_of_isMagicFaced_even hn hA with ⟨g, rfl⟩
  exact isGraphMagicFaced_of_iso (foldedAutGroupToGraphAut n g)
    (stdEvenMagicFaced_isGraphMagicFaced hn)

/-- Theorem `thm:folded` (odd dimension): every magic-faced hypercube of odd dimension is a
magic-faced hierarchical folded hypercube along some distinguished direction `j`, where every
pair of entries on a line in direction `j` sums to `2 ^ n + 1`. -/
theorem exists_isGraphMagicFaced_hierarchical_of_isMagicFaced {n : ℕ} (hn : Odd n)
    {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃ j : Fin n, IsGraphMagicFaced (hierarchicalFoldedHypercubeGraph n j) A ∧
      ∀ x : Fin n → Bool, A x + A (flipBit j x) = 2 ^ n + 1 := by
  rcases exists_dir_and_aut_of_isMagicFaced_odd hn hA with ⟨j, hdir, ψ, rfl⟩
  exact ⟨j, isGraphMagicFaced_of_iso ψ (stdOddMagicFaced_isGraphMagicFaced hn j), hdir⟩

/-- Uniqueness of the distinguished coordinate direction `j` in odd dimension. -/
theorem existsUnique_distinguished_dir_of_isMagicFaced {n : ℕ} (hn : Odd n)
    {A : (Fin n → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃! j : Fin n, ∀ x : Fin n → Bool, A x + A (flipBit j x) = 2 ^ n + 1 := by
  rcases exists_isGraphMagicFaced_hierarchical_of_isMagicFaced hn hA with ⟨j, _, hj⟩
  refine ⟨j, hj, fun j' hj' ↦ by_contra fun hne ↦ ?_⟩
  have hfl := isMagicFaced_injective hA (show A (flipBit j' (fun _ ↦ false)) =
    A (flipBit j (fun _ ↦ false)) by have := hj (fun _ ↦ false); have := hj' (fun _ ↦ false); omega)
  have := congrFun hfl j'; simp [hne] at this

/-! ### Theorem `thm:folded2`: uniqueness up to graph automorphisms and graph embeddings -/

/-- Theorem `thm:folded2`(a) (even dimension): a labeling of `FQ_n` is magic-faced if and only if
it lies in the unique faithful `Aut(FQ_n)`-orbit of `stdEvenMagicFaced n`. -/
theorem isGraphMagicFaced_folded_iff_existsUnique_aut {n : ℕ} (hn : Even n)
    (B : (Fin n → Bool) → ℕ) :
    IsGraphMagicFaced (foldedHypercubeGraph n) B ↔
      ∃! ψ : foldedHypercubeGraph n ≃g foldedHypercubeGraph n,
        B = stdEvenMagicFaced n ∘ ψ :=
  ⟨fun hB ↦
    let ⟨g, hg⟩ := exists_foldedAut_of_isMagicFaced_even hn
      (isMagicFaced_of_isGraphMagicFaced_of_le (hypercubeGraph_le_foldedHypercubeGraph n) hB)
    ⟨foldedAutGroupToGraphAut n g, hg, fun _ hψ ↦ RelIso.ext fun x ↦
      isMagicFaced_injective (stdEvenMagicFaced_isMagicFaced hn) (congrFun (hψ.symm.trans hg) x)⟩,
   fun ⟨ψ, hψ, _⟩ ↦ hψ ▸ isGraphMagicFaced_of_iso ψ (stdEvenMagicFaced_isGraphMagicFaced hn)⟩

/-- Theorem `thm:folded2`(b) (even dimension): canonical bijection between graph embeddings
$Q_n \hookrightarrow FQ_n$ and magic-faced hypercubes of even dimension `n`. -/
noncomputable def magicFacedEquivFoldedEmbedding {n : ℕ} (hn : Even n) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n) ≃
      {A : (Fin n → Bool) → ℕ // IsMagicFaced A} :=
  Equiv.ofBijective
    (fun φ ↦ ⟨stdEvenMagicFaced n ∘ φ.1,
      isMagicFaced_of_graphEmbedding φ (stdEvenMagicFaced_isGraphMagicFaced hn)⟩)
    ⟨fun _ _ h ↦ Subtype.ext (DFunLike.ext _ _ fun x ↦
        isMagicFaced_injective (stdEvenMagicFaced_isMagicFaced hn)
          (congrFun (congrArg Subtype.val h) x)),
     fun ⟨_, hA⟩ ↦ by
      rcases exists_foldedAut_of_isMagicFaced_even hn hA with ⟨g, hg⟩
      exact ⟨(foldedGraphEmbeddingEquivAut hn).symm (foldedAutGroupToGraphAut n g),
        Subtype.ext (funext fun x ↦ by simpa using (congrFun hg x).symm)⟩⟩

@[simp]
theorem magicFacedEquivFoldedEmbedding_apply {n : ℕ} (hn : Even n)
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (foldedHypercubeGraph n)) :
    (magicFacedEquivFoldedEmbedding hn φ : (Fin n → Bool) → ℕ) =
      stdEvenMagicFaced n ∘ φ.1 := by
  rfl

/-- Theorem `thm:folded2`(a) (odd dimension): a labeling of `H_{j₀} FQ_n` is magic-faced if and
only if it lies in the unique faithful `Aut(H_{j₀} FQ_n)`-orbit of `stdOddMagicFaced n j₀`. -/
theorem isGraphMagicFaced_hierarchical_iff_existsUnique_aut {n : ℕ} (hn : Odd n) (j₀ : Fin n)
    (B : (Fin n → Bool) → ℕ) :
    IsGraphMagicFaced (hierarchicalFoldedHypercubeGraph n j₀) B ↔
      ∃! ψ : hierarchicalFoldedHypercubeGraph n j₀ ≃g hierarchicalFoldedHypercubeGraph n j₀,
        B = stdOddMagicFaced n j₀ ∘ ψ :=
  ⟨fun hB ↦
    let ⟨ψ, hψ⟩ := (hierarchical_dir_and_aut_of_graphMagicFaced hn j₀ hB).2
    ⟨ψ, hψ, fun _ hψ' ↦ RelIso.ext fun x ↦
      isMagicFaced_injective (stdOddMagicFaced_isMagicFaced hn j₀)
        (congrFun (hψ'.symm.trans hψ) x)⟩,
   fun ⟨ψ, hψ, _⟩ ↦ hψ ▸ isGraphMagicFaced_of_iso ψ (stdOddMagicFaced_isGraphMagicFaced hn j₀)⟩

/-- Theorem `thm:folded2`(b) (odd dimension): canonical bijection between graph embeddings
$Q_n \hookrightarrow H_{j_0} FQ_n$ and magic-faced hypercubes of odd dimension `n`. -/
noncomputable def magicFacedEquivHierarchicalEmbedding {n : ℕ} (hn : Odd n) (j₀ : Fin n) :
    GraphEmbedding (SimpleGraph.hypercubeGraph n) (hierarchicalFoldedHypercubeGraph n j₀) ≃
      {A : (Fin n → Bool) → ℕ // IsMagicFaced A} :=
  Equiv.ofBijective
    (fun φ ↦ ⟨stdOddMagicFaced n j₀ ∘ φ.1,
      isMagicFaced_of_graphEmbedding φ (stdOddMagicFaced_isGraphMagicFaced hn j₀)⟩)
    ⟨fun _ _ h ↦ Subtype.ext (DFunLike.ext _ _ fun x ↦
        isMagicFaced_injective (stdOddMagicFaced_isMagicFaced hn j₀)
          (congrFun (congrArg Subtype.val h) x)),
     fun ⟨A, hA⟩ ↦ by
      rcases exists_isGraphMagicFaced_hierarchical_of_isMagicFaced hn hA with ⟨j, hAj, _⟩
      let iso := (hierarchicalFoldedIsoBoxProd j).trans (hierarchicalFoldedIsoBoxProd j₀).symm
      rcases ((isGraphMagicFaced_hierarchical_iff_existsUnique_aut hn j₀ _).mp
        (isGraphMagicFaced_of_iso iso.symm hAj)).exists with ⟨ψ, hψ⟩
      let e := iso.trans ψ
      refine ⟨⟨⟨e, fun h ↦ e.map_rel_iff.mpr
        (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j h)⟩,
        fun _ _ h ↦ e.injective h⟩, Subtype.ext (funext fun x ↦ ?_)⟩
      simpa [e, Function.comp_apply] using (congrFun hψ (iso x)).symm⟩

@[simp]
theorem magicFacedEquivHierarchicalEmbedding_apply {n : ℕ} (hn : Odd n) (j₀ : Fin n)
    (φ : GraphEmbedding (SimpleGraph.hypercubeGraph n) (hierarchicalFoldedHypercubeGraph n j₀)) :
    (magicFacedEquivHierarchicalEmbedding hn j₀ φ : (Fin n → Bool) → ℕ) =
      stdOddMagicFaced n j₀ ∘ φ.1 := by
  rfl

/-! ### Theorem `thm:main`: existence, orbit classification, and exact counts -/

/-- Theorem `thm:main` (existence): a magic-faced hypercube exists in every dimension `n`. -/
theorem exists_isMagicFaced (n : ℕ) : ∃ A : (Fin n → Bool) → ℕ, IsMagicFaced A :=
  (Nat.even_or_odd n).elim (fun hn ↦ ⟨stdEvenMagicFaced n, stdEvenMagicFaced_isMagicFaced hn⟩)
    fun hn ↦ ⟨stdOddMagicFaced n ⟨0, hn.pos⟩, stdOddMagicFaced_isMagicFaced hn ⟨0, hn.pos⟩⟩

/-- Faithful permutation action $G_n \to S_{2^n}$ of `FoldedAutGroup n` on `Fin n → Bool`. -/
def foldedAutGroupToPerm (n : ℕ) : FoldedAutGroup n →* Equiv.Perm (Fin n → Bool) where
  toFun g := (foldedAutGroupToGraphAut n g).toEquiv
  map_one' := Equiv.ext fun x ↦ by simp [RelIso.one_apply]
  map_mul' g h := Equiv.ext fun x ↦ by simp [map_mul, RelIso.mul_apply, Equiv.Perm.mul_apply]

@[simp]
theorem foldedAutGroupToPerm_apply (n : ℕ) (g : FoldedAutGroup n) (x : Fin n → Bool) :
    foldedAutGroupToPerm n g x = foldedAutGroupToGraphAut n g x :=
  congrFun (RelIso.coe_fn_toEquiv (foldedAutGroupToGraphAut n g)) x

/-- For `n ≠ 1`, `foldedAutGroupToPerm n` embeds `FoldedAutGroup n` as a subgroup of
`Equiv.Perm (Fin n → Bool)` ($G_n \subset S_{2^n}$). -/
theorem foldedAutGroupToPerm_injective {n : ℕ} (hn : n ≠ 1) :
    Function.Injective (foldedAutGroupToPerm n) :=
  fun _ _ h ↦ foldedAutGroupToGraphAut_injective hn
    (RelIso.ext fun x ↦ by simpa using Equiv.congr_fun h x)

/-- Theorem `thm:main`(a) (even dimension): the magic-faced hypercubes of even dimension `n` form
a single faithful orbit under `FoldedAutGroup n`. -/
theorem isMagicFaced_iff_existsUnique_foldedAut {n : ℕ} (hn : Even n) (A : (Fin n → Bool) → ℕ) :
    IsMagicFaced A ↔
      ∃! g : FoldedAutGroup n, A = stdEvenMagicFaced n ∘ foldedAutGroupToGraphAut n g :=
  ⟨fun hA ↦
    let ⟨g, hg⟩ := exists_foldedAut_of_isMagicFaced_even hn hA
    ⟨g, hg, fun _ hg' ↦ foldedAutGroupToGraphAut_injective (by rcases hn with ⟨m, rfl⟩; omega)
      (RelIso.ext fun x ↦ isMagicFaced_injective (stdEvenMagicFaced_isMagicFaced hn)
        (congrFun (hg'.symm.trans hg) x))⟩,
   fun ⟨g, hg, _⟩ ↦ hg ▸ isMagicFaced_of_isGraphMagicFaced_of_le
    (hypercubeGraph_le_foldedHypercubeGraph n)
    (isGraphMagicFaced_of_iso (foldedAutGroupToGraphAut n g)
      (stdEvenMagicFaced_isGraphMagicFaced hn))⟩

/-- Theorem `thm:main` (even count): there are `2 ^ n * (n + 1)!` magic-faced hypercubes of even
dimension `n`. -/
theorem card_magicFaced_even {n : ℕ} (hn : Even n) :
    Fintype.card {A : (Fin n → Bool) → ℕ // IsMagicFaced A} = 2 ^ n * (n + 1).factorial := by
  rw [← Fintype.card_congr (magicFacedEquivFoldedEmbedding hn), card_foldedGraphEmbedding hn]

/-- Multiplicative isomorphism $G_{n,j} \cong \mathrm{Aut}(H_j FQ_n)$ for odd `n`. -/
noncomputable def hierarchicalAutGroupToGraphAut {n : ℕ} (hn : Odd n) (j : Fin n) :
    HierarchicalAutGroup n ≃*
      (hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j) :=
  (hierarchicalAutEquiv hn j).symm

theorem hierarchicalAutGroupToGraphAut_def {n : ℕ} (hn : Odd n) (j : Fin n) :
    hierarchicalAutGroupToGraphAut hn j = (hierarchicalAutEquiv hn j).symm := by
  rfl

/-- Faithful permutation action $G_{n,j} \to S_{2^n}$ of `HierarchicalAutGroup n` on
`Fin n → Bool`. -/
noncomputable def hierarchicalAutGroupToPerm {n : ℕ} (hn : Odd n) (j : Fin n) :
    HierarchicalAutGroup n →* Equiv.Perm (Fin n → Bool) where
  toFun g := (hierarchicalAutGroupToGraphAut hn j g).toEquiv
  map_one' := Equiv.ext fun x ↦ by simp [RelIso.one_apply]
  map_mul' g h := Equiv.ext fun x ↦ by simp [RelIso.mul_apply, Equiv.Perm.mul_apply]

@[simp]
theorem hierarchicalAutGroupToPerm_apply {n : ℕ} (hn : Odd n) (j : Fin n)
    (g : HierarchicalAutGroup n) (x : Fin n → Bool) :
    hierarchicalAutGroupToPerm hn j g x = hierarchicalAutGroupToGraphAut hn j g x :=
  congrFun (RelIso.coe_fn_toEquiv (hierarchicalAutGroupToGraphAut hn j g)) x

/-- For every odd `n` and direction `j`, `hierarchicalAutGroupToPerm hn j` embeds
`HierarchicalAutGroup n` as a subgroup of `Equiv.Perm (Fin n → Bool)` ($G_{n,j} \subset S_{2^n}$).
-/
theorem hierarchicalAutGroupToPerm_injective {n : ℕ} (hn : Odd n) (j : Fin n) :
    Function.Injective (hierarchicalAutGroupToPerm hn j) :=
  fun _ _ h ↦ (hierarchicalAutGroupToGraphAut hn j).injective
    (RelIso.ext fun x ↦ by simpa using Equiv.congr_fun h x)

/-- Theorem `thm:main`(b) (odd dimension): for each fixed direction `j`, the magic-faced
hypercubes of odd dimension `n` with distinguished direction `j` form a single faithful orbit
under `Aut(H_j FQ_n)`. -/
theorem isMagicFaced_with_dir_iff_existsUnique_hierarchicalAut {n : ℕ} (hn : Odd n) (j : Fin n)
    (A : (Fin n → Bool) → ℕ) :
    (IsMagicFaced A ∧ ∀ x : Fin n → Bool, A x + A (flipBit j x) = 2 ^ n + 1) ↔
      ∃! ψ : hierarchicalFoldedHypercubeGraph n j ≃g hierarchicalFoldedHypercubeGraph n j,
        A = stdOddMagicFaced n j ∘ ψ :=
  ⟨fun ⟨hA, hdir⟩ ↦ by
    rcases exists_isGraphMagicFaced_hierarchical_of_isMagicFaced hn hA with ⟨j', hAj', hdir'⟩
    have hj_eq : j' = j :=
      (existsUnique_distinguished_dir_of_isMagicFaced hn hA).unique hdir' hdir
    subst hj_eq; exact (isGraphMagicFaced_hierarchical_iff_existsUnique_aut hn j' A).mp hAj',
   fun ⟨ψ, hψ, _⟩ ↦
    have hG := hψ ▸ isGraphMagicFaced_of_iso ψ (stdOddMagicFaced_isGraphMagicFaced hn j)
    ⟨isMagicFaced_of_isGraphMagicFaced_of_le
        (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j) hG,
      (hierarchical_dir_and_aut_of_graphMagicFaced hn j hG).1⟩⟩

/-- Theorem `thm:main`(b) (odd dimension, group action): for each fixed direction `j`, the
magic-faced hypercubes of odd dimension `n` with distinguished direction `j` form a single
faithful orbit under `HierarchicalAutGroup n`. -/
theorem isMagicFaced_with_dir_iff_existsUnique_hierarchicalAutGroup {n : ℕ} (hn : Odd n)
    (j : Fin n) (A : (Fin n → Bool) → ℕ) :
    (IsMagicFaced A ∧ ∀ x : Fin n → Bool, A x + A (flipBit j x) = 2 ^ n + 1) ↔
      ∃! g : HierarchicalAutGroup n,
        A = stdOddMagicFaced n j ∘ hierarchicalAutGroupToGraphAut hn j g := by
  rw [isMagicFaced_with_dir_iff_existsUnique_hierarchicalAut hn j A]
  let e := hierarchicalAutGroupToGraphAut hn j
  exact ⟨fun ⟨ψ, hψ, huniq⟩ ↦ ⟨e.symm ψ, by simpa [e] using hψ, fun g hg ↦
      e.injective (by simpa [e] using huniq (e g) hg)⟩,
    fun ⟨g, hg, huniq⟩ ↦ ⟨e g, hg, fun ψ hψ ↦ by
      simpa [e] using congrArg e (huniq (e.symm ψ) (by simpa [e] using hψ))⟩⟩

/-- Theorem `thm:main` (odd count): there are `n * (2 ^ n * n!)` magic-faced hypercubes of odd
dimension `n`. -/
theorem card_magicFaced_odd {n : ℕ} (hn : Odd n) :
    Fintype.card {A : (Fin n → Bool) → ℕ // IsMagicFaced A} = n * (2 ^ n * n.factorial) := by
  rw [← Fintype.card_congr (magicFacedEquivHierarchicalEmbedding hn ⟨0, hn.pos⟩),
    card_hierarchicalGraphEmbedding hn ⟨0, hn.pos⟩]

/-! ### Remark: non-existence of mismatched folded structures -/

private theorem not_injOn_coordHypercube_of_two_zeros {n : ℕ} {b : Fin (n + 1) → ℝ}
    {k₁ k₂ : Fin n} (h12 : k₁ ≠ k₂) (hb1 : b k₁.succ = 0) (hb2 : b k₂.succ = 0)
    (hinj : Set.InjOn (coordHypercube 0 b) Set.univ) : False := by
  let x₂ : Fin n → Bool := vertexOfSubset {k₁, k₂}
  have hev : Even (vertexSupport x₂).card := by
    rw [vertexSupport_vertexOfSubset, Finset.card_pair h12]; exact ⟨1, rfl⟩
  have hval : coordHypercube 0 b x₂ = coordHypercube 0 b (fun _ ↦ false) := by
    rw [coordHypercube_const_false, coordHypercube_apply_even _ _ hev,
      vertexSupport_vertexOfSubset, zero_add, Finset.sum_pair h12, hb1, hb2, add_zero]
  have hcard := congrArg (fun x ↦ (vertexSupport x).card)
    (hinj (Set.mem_univ x₂) (Set.mem_univ _) hval)
  rw [vertexSupport_vertexOfSubset, Finset.card_pair h12, vertexSupport_const_false,
    Finset.card_empty] at hcard; omega

/-- Remark (odd `n ≥ 3`): no magic-faced folded hypercube exists in odd dimension `n ≥ 3`. -/
theorem not_exists_isGraphMagicFaced_folded_of_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    ¬ ∃ A : (Fin n → Bool) → ℕ, IsGraphMagicFaced (foldedHypercubeGraph n) A := by
  rintro ⟨A, hA⟩
  rcases translate_to_one_coord (isMagicFaced_of_isGraphMagicFaced_of_le
    (hypercubeGraph_le_foldedHypercubeGraph n) hA) with ⟨v₀, b, _, hcoord, hbij⟩
  have hG_R := coord_isGraphFaceMagicWith_of_graphMagicFaced (by omega)
    (hypercubeGraph_le_foldedHypercubeGraph n) (transFoldedAut v₀) (fun _ ↦ rfl) hA hcoord
  have hbj : ∀ j : Fin n, b j.succ = 0 := fun j ↦ by
    let w₀ : Fin n → Bool := fun _ ↦ false
    let w₁ := flipBit j w₀; let w₂ := antipode w₁; let w₃ := antipode w₀
    have hs1 : vertexSupport w₁ = {j} := by rw [vertexSupport_flipBit_of_false rfl]; simp [w₀]
    have hs2 : vertexSupport w₂ = ({j} : Finset (Fin n))ᶜ := by rw [vertexSupport_antipode, hs1]
    have hs3 : (vertexSupport w₃)ᶜ = ∅ := by
      rw [vertexSupport_antipode, vertexSupport_const_false, compl_compl]
    have hc0 : (vertexSupport w₀).card = 0 := by simp [w₀]
    have hc1 : (vertexSupport w₁).card = 1 := by simp [hs1]
    have hc2 : (vertexSupport w₂).card = n - 1 := by rw [card_vertexSupport_antipode, hc1]
    have hc3 : (vertexSupport w₃).card = n := by rw [card_vertexSupport_antipode, hc0, Nat.sub_zero]
    have hne : ∀ {x y : Fin n → Bool},
        (vertexSupport x).card ≠ (vertexSupport y).card → x ≠ y := fun h hxy ↦ h (by rw [hxy])
    have hsum := (isGraphFaceMagicWith_iff _ _ _).mp hG_R w₀ w₁ w₂ w₃
      ((isFourCycle_iff _ _ _ _ _).mpr ⟨hne (by omega), hne (by omega), hne (by omega),
        hne (by omega), hne (by omega), hne (by omega),
        foldedHypercubeGraph_adj.mpr (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, rfl⟩)),
        foldedHypercubeGraph_adj.mpr (Or.inr ⟨hne (by omega), rfl⟩),
        foldedHypercubeGraph_adj.mpr (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr
          ⟨j, by simp [w₂, w₁, w₃, antipode_flipBit]⟩)),
        foldedHypercubeGraph_adj.mpr (Or.inr ⟨hne (by omega), (antipode_antipode w₀).symm⟩)⟩)
    rw [coordHypercube_const_false, coordHypercube_apply_odd _ _ (by simp [hc1]),
      coordHypercube_apply_even _ _ (by rw [hc2]; rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩),
      coordHypercube_apply_odd _ _ (by rw [hc3]; exact Nat.not_even_iff_odd.mpr hn),
      hs1, hs2, hs3, Finset.sum_empty, Fin.sum_univ_succ] at hsum
    linarith [show b j.succ + ∑ k ∈ ({j} : Finset (Fin n))ᶜ, b k.succ = ∑ k : Fin n, b k.succ by
      simpa using Finset.sum_add_sum_compl ({j} : Finset (Fin n)) (fun k ↦ b k.succ)]
  exact not_injOn_coordHypercube_of_two_zeros
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from fun h ↦ by simpa using congrArg Fin.val h)
    (hbj _) (hbj _) hbij.injOn

/-- Remark (even `n ≥ 4`): no magic-faced hierarchical folded hypercube exists in even dimension
`n ≥ 4`. -/
theorem not_exists_isGraphMagicFaced_hierarchical_of_even {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (j : Fin n) :
    ¬ ∃ A : (Fin n → Bool) → ℕ, IsGraphMagicFaced (hierarchicalFoldedHypercubeGraph n j) A := by
  rintro ⟨A, hA⟩
  rcases translate_to_one_coord (isMagicFaced_of_isGraphMagicFaced_of_le
    (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j) hA) with ⟨v₀, b, _, hcoord, hbij⟩
  have hG_R := coord_isGraphFaceMagicWith_of_graphMagicFaced (by omega)
    (hypercubeGraph_le_hierarchicalFoldedHypercubeGraph n j)
    (transHierarchicalAut j v₀) (fun _ ↦ rfl) hA hcoord
  have hbk : ∀ k : Fin n, k ≠ j → b k.succ = 0 := fun k hkj ↦ by
    let w₀ : Fin n → Bool := fun _ ↦ false
    let w₁ := flipBit k w₀; let w₂ := flipBit j (antipode w₁); let w₃ := flipBit j (antipode w₀)
    have hs1 : vertexSupport w₁ = {k} := by rw [vertexSupport_flipBit_of_false rfl]; simp [w₀]
    have hs2 : vertexSupport w₂ = ({j, k} : Finset (Fin n))ᶜ := by
      ext r; by_cases hrj : r = j
      · subst hrj; simp [w₂, w₁, w₀, hkj.symm]
      · by_cases hrk : r = k
        · subst hrk; simp [w₂, w₁, w₀, hkj]
        · simp [w₂, w₁, w₀, hrj, hrk]
    have hs3 : vertexSupport w₃ = ({j} : Finset (Fin n))ᶜ := by
      ext r; by_cases hrj : r = j <;> simp [w₃, w₀, hrj]
    have hc0 : (vertexSupport w₀).card = 0 := by simp [w₀]
    have hc1 : (vertexSupport w₁).card = 1 := by simp [hs1]
    have hc2 : (vertexSupport w₂).card = n - 2 := by
      rw [hs2, Finset.card_compl, Fintype.card_fin, Finset.card_pair hkj.symm]
    have hc3 : (vertexSupport w₃).card = n - 1 := by
      rw [hs3, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    have hne : ∀ {x y : Fin n → Bool},
        (vertexSupport x).card ≠ (vertexSupport y).card → x ≠ y := fun h hxy ↦ h (by rw [hxy])
    have hsum := (isGraphFaceMagicWith_iff _ _ _).mp hG_R w₀ w₁ w₂ w₃
      ((isFourCycle_iff _ _ _ _ _).mpr ⟨hne (by omega), hne (by omega), hne (by omega),
        hne (by omega), hne (by omega), hne (by omega),
        hierarchicalFoldedHypercubeGraph_adj.mpr
          (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr ⟨k, rfl⟩)),
        hierarchicalFoldedHypercubeGraph_adj.mpr
          (Or.inr ⟨hne (by omega), by simp [w₂, w₁, w₀, hkj.symm], fun r hr ↦ by simp [w₂, hr]⟩),
        hierarchicalFoldedHypercubeGraph_adj.mpr (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr
          ⟨k, by simp [w₂, w₁, w₃, flipBit_comm k j, antipode_flipBit]⟩)),
        hierarchicalFoldedHypercubeGraph_adj.mpr
          (Or.inr ⟨hne (by omega), by simp [w₃, w₀], fun r hr ↦ by simp [w₃, w₀, hr]⟩)⟩)
    rw [coordHypercube_const_false, coordHypercube_apply_odd _ _ (by simp [hc1]),
      coordHypercube_apply_even _ _ (by rw [hc2]; rcases hn with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩),
      coordHypercube_apply_odd _ _ (by rw [hc3]; rcases hn with ⟨m, rfl⟩; rintro ⟨t, ht⟩; omega),
      hs1, hs2, hs3, compl_compl, Finset.sum_singleton, Fin.sum_univ_succ] at hsum
    have hjoin : b j.succ + ∑ r ∈ ({j, k} : Finset (Fin n))ᶜ, b r.succ =
        ∑ r ∈ ({k} : Finset (Fin n))ᶜ, b r.succ := by
      rw [← Finset.sum_singleton (f := fun r : Fin n ↦ b r.succ), ← Finset.sum_union
        (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
          rw [Finset.mem_singleton.mp hr1] at hr2; simp at hr2)]
      congr 1; ext r; by_cases hrj : r = j
      · subst hrj; simp [hkj.symm]
      · simp [hrj]
    linarith [show b k.succ + ∑ r ∈ ({k} : Finset (Fin n))ᶜ, b r.succ = ∑ r : Fin n, b r.succ by
      simpa using Finset.sum_add_sum_compl ({k} : Finset (Fin n)) (fun r ↦ b r.succ)]
  rcases Finset.one_lt_card.mp (show 1 < (Finset.univ.erase j : Finset (Fin n)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega)
    with ⟨k₁, hk₁, k₂, hk₂, h12⟩
  exact not_injOn_coordHypercube_of_two_zeros h12
    (hbk k₁ (Finset.ne_of_mem_erase hk₁)) (hbk k₂ (Finset.ne_of_mem_erase hk₂)) hbij.injOn

/-! ### Remark: folded hypercube as antipodal quotient of $Q_{n+1}$ -/

/-- For `n = 0`, `hypercubeGraph (0 + 1) = Q_1` has diameter `1 < 2` and therefore does not
satisfy `SimpleGraph.IsAntipodal` (even though identifying its two vertices yields the 1-vertex
graph $FQ_0$). -/
theorem not_isAntipodal_hypercubeGraph_one : ¬ (SimpleGraph.hypercubeGraph 1).IsAntipodal := by
  intro h
  have h2 := ((SimpleGraph.isAntipodal_def _).mp h).2.1
  rw [SimpleGraph.diam_hypercubeGraph] at h2
  omega

/-- Remark (first description of $FQ_n$, L266–270): for `1 ≤ n`, $FQ_n$ is isomorphic to the
$(n+1)$-cube $Q_{n+1}$ with antipodal pairs identified (`SimpleGraph.foldedGraph`). For `2 ≤ n`
this composes `SimpleGraph.enhancedHypercubeGraphOneIsoFoldedCubeGraph` and
`SimpleGraph.foldedGraphHypercubeIso`; for `n = 1` it identifies the antipodal pairs of $Q_2$ to
yield $K_2 \cong FQ_1$. -/
def foldedHypercubeGraph_iso_foldedGraph {n : ℕ} (hn : 1 ≤ n) :
    foldedHypercubeGraph n ≃g
      SimpleGraph.foldedGraph (SimpleGraph.hypercubeGraph (n + 1))
        (SimpleGraph.isAntipodal_hypercubeGraph (by omega)) :=
  if hn2 : 2 ≤ n then
    (SimpleGraph.enhancedHypercubeGraphOneIsoFoldedCubeGraph n hn2).trans
      (SimpleGraph.foldedGraphHypercubeIso (n + 1) (by omega)).symm
  else
    let hAnt := SimpleGraph.isAntipodal_hypercubeGraph (n := n + 1) (by omega)
    let toF :
        (Fin n → Bool) → Quotient ((SimpleGraph.hypercubeGraph (n + 1)).antipodalSetoid hAnt) :=
      fun x ↦ ⟦SimpleGraph.cubeCoverSection (n + 1) x⟧
    let invF :
        Quotient ((SimpleGraph.hypercubeGraph (n + 1)).antipodalSetoid hAnt) → (Fin n → Bool) :=
      Quotient.lift (SimpleGraph.cubeCoverMap (n + 1) (by omega)) fun u v huv ↦
        (SimpleGraph.cubeCoverMap_eq_iff (n + 1) (by omega) u v).mpr
          ((SimpleGraph.cubeAntipodalRel_iff u v).mp huv)
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ SimpleGraph.cubeCoverMap_section (n + 1) (by omega) x
      right_inv := fun q ↦ Quotient.inductionOn q fun u ↦ Quotient.sound
        ((SimpleGraph.cubeAntipodalRel_iff _ u).mpr
          ((SimpleGraph.cubeCoverMap_eq_iff (n + 1) (by omega) _ u).mp
            (SimpleGraph.cubeCoverMap_section (n + 1) (by omega) _)))
      map_rel_iff' := fun {x y} ↦ by
        have hn1 : n = 1 := by omega
        have hinv : ∀ a b : Fin n → Bool, toF a = toF b → a = b := fun a b h ↦ by
          have h1 := congrArg invF h
          change SimpleGraph.cubeCoverMap (n + 1) _ (SimpleGraph.cubeCoverSection (n + 1) a) =
              SimpleGraph.cubeCoverMap (n + 1) _ (SimpleGraph.cubeCoverSection (n + 1) b) at h1
          rwa [SimpleGraph.cubeCoverMap_section, SimpleGraph.cubeCoverMap_section] at h1
        change (SimpleGraph.foldedGraph (SimpleGraph.hypercubeGraph (n + 1)) hAnt).Adj
            (toF x) (toF y) ↔ (foldedHypercubeGraph n).Adj x y
        rw [SimpleGraph.foldedGraph_adj, foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit]
        constructor
        · rintro ⟨hne, -⟩
          have hne' : x ≠ y := fun h ↦ hne (congrArg toF h)
          refine Or.inr ⟨hne', funext fun i ↦ ?_⟩
          rw [antipode_apply]
          by_contra hEq
          exact hne' (funext fun k ↦ by
            have hki : k = i := Fin.ext (by omega)
            subst hki; cases hx : y k <;> cases hy : x k <;> simp_all)
        · intro hxy
          have hne : x ≠ y := by
            rcases hxy with ⟨i, rfl⟩ | ⟨hne, _⟩
            · exact (flipBit_ne_self i x).symm
            · exact hne
          refine ⟨fun h ↦ hne (hinv x y h), _, _, rfl, rfl,
            hypercubeGraph_adj_iff_flipBit.mpr ⟨⟨1, by omega⟩, funext fun k ↦ ?_⟩⟩
          rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
          · have heq_k : k = ⟨0, by omega⟩ := Fin.ext hk0
            rw [heq_k, flipBit_apply_ne (Fin.ne_of_val_ne Nat.zero_ne_one)]; rfl
          · have heq_k : k = ⟨1, by omega⟩ := Fin.ext hk1
            have hxy0 : x ⟨0, by omega⟩ ≠ y ⟨0, by omega⟩ := fun h0 ↦ hne (funext fun r ↦ by
              have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
              exact hr ▸ h0)
            rw [heq_k, flipBit_apply_same]
            change y ⟨0, by omega⟩ = !(x ⟨0, by omega⟩)
            cases hx0 : x ⟨0, by omega⟩ <;> cases hy0 : y ⟨0, by omega⟩ <;> simp_all }

theorem foldedHypercubeGraph_iso_foldedGraph_apply {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    foldedHypercubeGraph_iso_foldedGraph hn x = ⟦SimpleGraph.cubeCoverSection (n + 1) x⟧ := by
  dsimp [foldedHypercubeGraph_iso_foldedGraph]; split_ifs <;> rfl

theorem foldedHypercubeGraph_iso_foldedGraph_symm_apply_mk {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n + 1) → Bool) :
    (foldedHypercubeGraph_iso_foldedGraph hn).symm ⟦u⟧ =
      SimpleGraph.cubeCoverMap (n + 1) (by omega) u := by
  dsimp [foldedHypercubeGraph_iso_foldedGraph]; split_ifs <;> rfl

/-! ### Theorem `thm:associative` and the `n = 1` boundary case -/

private theorem hypercubeAut_comm_antipode {n : ℕ}
    (ψ : SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n) (x : Fin n → Bool) :
    ψ (antipode x) = antipode (ψ x) := by
  rcases SimpleGraph.exists_perm_xor_of_hypercubeGraph_iso ψ with ⟨σ, a, hψ⟩
  funext i; rw [antipode_apply, hψ, hψ, antipode_apply]; cases x (σ i) <;> cases a i <;> rfl

private def hypercubeAutToFoldedAut {n : ℕ}
    (ψ : SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n) :
    foldedHypercubeGraph n ≃g foldedHypercubeGraph n where
  toEquiv := ψ.toEquiv
  map_rel_iff' {x y} := by
    change (foldedHypercubeGraph n).Adj (ψ x) (ψ y) ↔ _
    simp only [foldedHypercubeGraph_adj, ψ.map_rel_iff, ψ.injective.ne_iff,
      ← hypercubeAut_comm_antipode ψ, ψ.injective.eq_iff]

/-- Theorem `thm:associative` (even dimension): a hypercube of even dimension `n` is both
magic-faced and associative if and only if it lies in the unique faithful `Aut(Q_n)`-orbit of
`stdEvenMagicFaced n`. -/
theorem isMagicFaced_and_isAssociative_iff_existsUnique_hypercubeAut {n : ℕ} (hn : Even n)
    (A : (Fin n → Bool) → ℕ) :
    (IsMagicFaced A ∧ IsAssociative A) ↔
      ∃! ψ : SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n,
        A = stdEvenMagicFaced n ∘ ψ := by
  constructor
  · rintro ⟨hA, hAssoc⟩
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨1, funext fun x ↦ isMagicFaced_zero_eq hA x,
        fun _ _ ↦ RelIso.ext fun _ ↦ Subsingleton.elim _ _⟩
    · have hn2 : 2 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
      rcases translate_to_one_coord hA with ⟨v₀, b, _, hcoord, hbij⟩
      have hb0 : b 0 = 0 := (coordHypercube_isAssociative_iff_even hn (by omega)
        (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) 0 b).mp (by
          rcases (isAssociative_iff A).mp hAssoc with ⟨D, hD⟩
          refine (isAssociative_iff _).mpr ⟨(D : ℝ) - 2, (isAssociativeWith_iff _ _).mpr fun x ↦ ?_⟩
          have hcast := congrArg (Nat.cast : ℕ → ℝ)
            ((isAssociativeWith_iff A D).mp hD (transHypercubeAut v₀ x))
          rw [Nat.cast_add, ← transHypercubeAut_antipode] at hcast
          linarith [hcoord x, hcoord (antipode x)])
      have hmap := evenSubsetSums_eq_range_of_even_ge_two hn hn2 b (by
        rw [← bijOn_comp_equiv' (evenCoordEquiv hn),
          show evenSubsetSums b ∘ evenCoordEquiv hn = coordHypercube 0 b from
            funext fun x ↦ (coordHypercube_zero_eq_evenSubsetSums hn b x).symm]
        exact hbij)
      have htail : Finset.univ.val.map (fun i : Fin n ↦ b i.succ) =
          Finset.univ.val.map (fun i : Fin n ↦ (2 : ℝ) ^ i.1) := by
        rw [multiset_map_fin_succ b, hb0, range_val_eq_fin_val n, Multiset.map_map] at hmap
        exact (Multiset.cons_inj_right (0 : ℝ)).mp hmap
      rcases (multiset_map_eq_iff_perm (fun i : Fin n ↦ (2 : ℝ) ^ i.1)
          (fun i : Fin n ↦ b i.succ)).mp htail.symm with ⟨τ, hτ⟩
      let σ : Equiv.Perm (Fin (n + 1)) :=
        ⟨Fin.cases 0 (fun i ↦ (τ i).succ), Fin.cases 0 (fun i ↦ (τ.symm i).succ),
          fun k ↦ Fin.cases rfl (fun i ↦ by simp) k, fun k ↦ Fin.cases rfl (fun i ↦ by simp) k⟩
      let bStd : Fin (n + 1) → ℝ := Fin.cons 0 (fun i : Fin n ↦ (2 : ℝ) ^ i.1)
      have hb_eq : b = bStd ∘ σ := funext fun k ↦
        Fin.cases (by simp [σ, bStd, hb0]) (fun i ↦ by simp [σ, bStd, hτ i]) k
      let ψ_perm := SimpleGraph.hypercubeGraphPermFlip τ.symm (fun _ ↦ false)
      have hperm_eq : ∀ x : Fin n → Bool,
          foldedAutGroupToGraphAut n (SemidirectProduct.inr σ) x = ψ_perm x := fun x ↦
        funext fun i ↦ by
          rw [foldedAutGroupToGraphAut_apply, SemidirectProduct.left_inr,
            SemidirectProduct.right_inr, permActZMod2_apply, toAdd_one, Pi.zero_apply, zero_add]
          change boolEquivZMod2.symm (liftZMod2 (boolEquivZMod2 ∘ x) (τ.symm i).succ -
            liftZMod2 (boolEquivZMod2 ∘ x) 0) = _
          rw [liftZMod2_zero, liftZMod2_succ, sub_zero, Function.comp_apply,
            Equiv.symm_apply_apply]; simp [ψ_perm]
      let ψ := (transHypercubeAut v₀).trans ψ_perm
      have hAeq : A = stdEvenMagicFaced n ∘ ψ := funext fun x ↦ Nat.cast_injective (R := ℝ) (by
        have h1 := hcoord (transHypercubeAut v₀ x)
        rw [transHypercubeAut_invol, hb_eq,
          ← coordHypercube_comp_foldedAut_perm hn 0 bStd σ, hperm_eq] at h1
        have hstd := stdEvenMagicFaced_sub_one_real n (ψ x)
        change ((A x : ℕ) : ℝ) - 1 = coordHypercube 0 bStd (ψ x) at h1
        simp only [Function.comp_apply]; dsimp only [bStd] at h1; linarith)
      exact ⟨ψ, hAeq, fun _ hψ' ↦ RelIso.ext fun x ↦
        isMagicFaced_injective (stdEvenMagicFaced_isMagicFaced hn)
          (congrFun (hψ'.symm.trans hAeq) x)⟩
  · rintro ⟨ψ, rfl, _⟩
    refine ⟨isMagicFaced_of_isGraphMagicFaced_of_le (hypercubeGraph_le_foldedHypercubeGraph n)
        (isGraphMagicFaced_of_iso (hypercubeAutToFoldedAut ψ)
          (stdEvenMagicFaced_isGraphMagicFaced hn)), ?_⟩
    rcases (isAssociative_iff _).mp (stdEvenMagicFaced_isAssociative hn) with ⟨D, hD⟩
    exact (isAssociative_iff _).mpr ⟨D, (isAssociativeWith_iff _ _).mpr fun x ↦ by
      simp only [Function.comp_apply, hypercubeAut_comm_antipode ψ]
      exact (isAssociativeWith_iff _ _).mp hD (ψ x)⟩

/-- Theorem `thm:associative` (even count): there are `2 ^ n * n!` associative magic-faced
hypercubes of even dimension `n`. -/
theorem card_associative_magicFaced_even {n : ℕ} (hn : Even n) :
    Fintype.card {A : (Fin n → Bool) → ℕ // IsMagicFaced A ∧ IsAssociative A} =
      2 ^ n * n.factorial := by
  let e : (SimpleGraph.hypercubeGraph n ≃g SimpleGraph.hypercubeGraph n) ≃
      {A : (Fin n → Bool) → ℕ // IsMagicFaced A ∧ IsAssociative A} :=
    Equiv.ofBijective
      (fun ψ ↦ ⟨stdEvenMagicFaced n ∘ ψ,
        (isMagicFaced_and_isAssociative_iff_existsUnique_hypercubeAut hn _).mpr
          ⟨ψ, rfl, fun _ hψ' ↦ RelIso.ext fun x ↦
            isMagicFaced_injective (stdEvenMagicFaced_isMagicFaced hn) (congrFun hψ'.symm x)⟩⟩)
      ⟨fun _ _ h ↦ RelIso.ext fun x ↦ isMagicFaced_injective (stdEvenMagicFaced_isMagicFaced hn)
          (congrFun (congrArg Subtype.val h) x),
       fun ⟨A, hA⟩ ↦ by
        rcases ((isMagicFaced_and_isAssociative_iff_existsUnique_hypercubeAut hn A).mp hA).exists
          with ⟨ψ, hψ⟩
        exact ⟨ψ, Subtype.ext hψ.symm⟩⟩
  rw [← Fintype.card_congr e, card_hypercubeAut n]

/-- Theorem `thm:associative` (odd `n ≥ 3`): no associative magic-faced hypercube exists in odd
dimension `n ≥ 3`. -/
theorem not_exists_associative_magicFaced_of_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    ¬ ∃ A : (Fin n → Bool) → ℕ, IsMagicFaced A ∧ IsAssociative A := by
  rintro ⟨A, hA, hAssoc⟩
  rcases exists_isGraphMagicFaced_hierarchical_of_isMagicFaced hn hA with ⟨j, _, hdir⟩
  rcases (isAssociative_iff A).mp hAssoc with ⟨D, hD⟩
  have hD_eq : D = 2 ^ n + 1 := by
    have hsum1 : ∑ x : Fin n → Bool, (A x + A (antipode x)) = 2 ^ n * D := by
      simp [(isAssociativeWith_iff A D).mp hD]
    have hsum2 : ∑ x : Fin n → Bool, (A x + A (flipBit j x)) = 2 ^ n * (2 ^ n + 1) := by
      simp [hdir]
    have h2 : ∀ e : (Fin n → Bool) ≃ (Fin n → Bool),
        ∑ x : Fin n → Bool, (A x + A (e x)) = 2 * ∑ x : Fin n → Bool, A x := fun e ↦ by
      rw [Finset.sum_add_distrib, Equiv.sum_comp e A, two_mul]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity))
      (hsum1.symm.trans ((h2 ⟨antipode, antipode, antipode_antipode, antipode_antipode⟩).trans
        ((h2 ⟨flipBit j, flipBit j, flipBit_flipBit j, flipBit_flipBit j⟩).symm.trans hsum2)))
  subst hD_eq
  have h0 : A (antipode (fun _ ↦ false)) = A (flipBit j (fun _ ↦ false)) := by
    have := (isAssociativeWith_iff A _).mp hD (fun _ ↦ false); have := hdir (fun _ ↦ false); omega
  have hcard := congrArg (fun x ↦ (vertexSupport x).card) (isMagicFaced_injective hA h0)
  rw [card_vertexSupport_antipode, vertexSupport_flipBit_of_false rfl,
    Finset.card_insert_of_notMem (by simp), vertexSupport_const_false, Finset.card_empty,
    Nat.sub_zero] at hcard; omega

/-- Boundary witness for Theorem `thm:associative` at `n = 1`: the `1`-dimensional
hypercube `(1, 2)` is both magic-faced and associative. -/
theorem exists_associative_magicFaced_one :
    ∃ A : (Fin 1 → Bool) → ℕ, IsMagicFaced A ∧ IsAssociative A :=
  ⟨stdOddMagicFaced 1 0, stdOddMagicFaced_isMagicFaced odd_one 0,
    (isAssociative_iff _).mpr ⟨3, (isAssociativeWith_iff _ _).mpr fun x ↦ by
      have hant : antipode x = flipBit 0 x :=
        funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
      rw [hant]; exact stdOddMagicFaced_add_flipBit 0 x⟩⟩

end Papers.arxiv_2609_26762
