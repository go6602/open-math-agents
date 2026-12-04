import OMAReductions.R_arxiv_2302_11668_R1

-- Step arxiv-2302.11668.R1.H2: hypothesis H2 of reduction arxiv-2302.11668.R1
-- Credit: @go6602

namespace OMA.Arxiv230211668H2

open SimpleGraph Finset OMA.S_arxiv_2302_11668

/-! ### Part 1: Decidable rational packing certificate -/

private def checkEdge {n : ℕ} (E : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def checkDom {n : ℕ} (E : List (Fin n × Fin n)) (S : List (Fin n)) : Bool :=
  (List.finRange n).all fun v =>
    S.contains v || S.any fun u => checkEdge E u v

private def checkPacking {n : ℕ} (E : List (Fin n × Fin n)) (den : ℕ)
    (P : List (List (Fin n) × ℕ)) : Bool :=
  decide (0 < den) &&
  decide (7 * den ≤ 3 * (P.map Prod.snd).sum) &&
  P.all (fun p => checkDom E p.1) &&
  (List.finRange n).all fun v =>
    (P.map fun p => if p.1.contains v then p.2 else 0).sum ≤ den

private lemma sum_weighted_filter {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (key : List (Fin n) → α) (c : α → ℝ) (P : List (List (Fin n) × ℕ)) :
    ∑ S : α, c S * (((P.filter fun p => decide (key p.1 = S)).map Prod.snd).sum : ℝ) =
      (P.map fun p => c (key p.1) * (p.2 : ℝ)).sum := by
  induction P with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    have hsplit : ∀ S : α,
        c S * (((if decide (key hd.1 = S) then hd :: tl.filter (fun p => decide (key p.1 = S))
          else tl.filter (fun p => decide (key p.1 = S))).map Prod.snd).sum : ℝ) =
        (if key hd.1 = S then c S * (hd.2 : ℝ) else 0) +
          c S * (((tl.filter fun p => decide (key p.1 = S)).map Prod.snd).sum : ℝ) := by
      intro S
      by_cases h : key hd.1 = S
      · simp [h, mul_add]
      · simp [h]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

private lemma fdn_bddAbove {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    BddAbove {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, ¬ IsDominating G S → w S = 0) ∧
      (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  have h1 : ∀ S : Finset V, w S ≤ (S.card : ℝ) * w S := by
    intro S
    by_cases hdom : IsDominating G S
    · obtain ⟨v0⟩ := ‹Nonempty V›
      have hne : S.Nonempty := by
        rcases hdom v0 with hv | ⟨u, hu, _⟩
        · exact ⟨v0, hv⟩
        · exact ⟨u, hu⟩
      have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      simpa using mul_le_mul_of_nonneg_right hcard (hw0 S)
    · simp [hwd S hdom]
  calc ∑ S : Finset V, w S
      ≤ ∑ S : Finset V, (S.card : ℝ) * w S := Finset.sum_le_sum fun S _ => h1 S
    _ = ∑ S : Finset V, ∑ v : V, (if v ∈ S then w S else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        have hfilt : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ v : V, ∑ S : Finset V, (if v ∈ S then w S else 0) := Finset.sum_comm
    _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => hcov v
    _ = (Fintype.card V : ℝ) := by simp

private lemma fdn_ge_of_equiv {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (f : Fin n ≃ Fin n) (E : List (Fin n × Fin n)) (den : ℕ)
    (P : List (List (Fin n) × ℕ))
    (hcheck : checkPacking E den P = true)
    (hE : ∀ e ∈ E, G.Adj (f e.1) (f e.2)) :
    (7 : ℝ) / 3 ≤ fdn G := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [checkPacking, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hcheck
  rcases hcheck with ⟨⟨⟨hden, hsum⟩, hdomB⟩, hcovB⟩
  let img : List (Fin n) → Finset (Fin n) := fun L => (L.map f).toFinset
  have himg_mem : ∀ (L : List (Fin n)) (v : Fin n), f v ∈ img L ↔ L.contains v = true := by
    intro L v
    simp [img]
  have hdom : ∀ p ∈ P, IsDominating G (img p.1) := by
    intro p hp y
    have hdy := hdomB p hp
    simp only [checkDom, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      List.any_eq_true] at hdy
    rcases hdy (f.symm y) with hmem | ⟨u, hu, hedge⟩
    · left
      rw [← f.apply_symm_apply y, himg_mem]
      exact hmem
    · right
      refine ⟨f u, (himg_mem p.1 u).mpr (List.contains_iff_mem.mpr hu), ?_⟩
      simp only [checkEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hedge
      rcases hedge with ⟨e, he, ⟨rfl, h2⟩ | ⟨h1, rfl⟩⟩
      · rw [← f.apply_symm_apply y, ← h2]; exact hE e he
      · rw [← f.apply_symm_apply y, ← h1]; exact (hE e he).symm
  let w : Finset (Fin n) → ℝ := fun S =>
    (((P.filter fun p => decide (img p.1 = S)).map Prod.snd).sum : ℝ) / (den : ℝ)
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hw_nonneg : ∀ S, 0 ≤ w S := fun S => by positivity
  have hw_dom : ∀ S, ¬ IsDominating G S → w S = 0 := by
    intro S hS
    have hemp : (P.filter fun p => decide (img p.1 = S)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp hdec
      simp only [decide_eq_true_eq] at hdec
      exact hS (hdec ▸ hdom p hp)
    simp [w, hemp]
  have hw_cov : ∀ y : Fin n, ∑ S : Finset (Fin n), (if y ∈ S then w S else 0) ≤ 1 := by
    intro y
    have hrew : ∑ S : Finset (Fin n), (if y ∈ S then w S else 0) =
        (∑ S : Finset (Fin n), (if y ∈ S then (1 : ℝ) else 0) *
          (((P.filter fun p => decide (img p.1 = S)).map Prod.snd).sum : ℝ)) / (den : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hy : y ∈ S <;> simp [hy, w]
    rw [hrew, sum_weighted_filter img (fun S => if y ∈ S then (1 : ℝ) else 0) P]
    have hmap : (P.map fun p => (if y ∈ img p.1 then (1 : ℝ) else 0) * (p.2 : ℝ)).sum =
        (((P.map fun p => if p.1.contains (f.symm y) then p.2 else 0).sum : ℕ) : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      have hiff : y ∈ img p.1 ↔ p.1.contains (f.symm y) = true := by
        simpa [f.apply_symm_apply] using himg_mem p.1 (f.symm y)
      dsimp only [Function.comp_apply]
      by_cases hc : p.1.contains (f.symm y) = true
      · rw [if_pos (hiff.mpr hc), if_pos hc]; simp
      · rw [if_neg (mt hiff.mp hc), if_neg hc]; simp
    rw [hmap, div_le_one hdenR]
    exact_mod_cast hcovB (f.symm y)
  have hw_tot : ∑ S : Finset (Fin n), w S = ((P.map Prod.snd).sum : ℝ) / (den : ℝ) := by
    have hrew : ∑ S : Finset (Fin n), w S =
        (∑ S : Finset (Fin n), (1 : ℝ) *
          (((P.filter fun p => decide (img p.1 = S)).map Prod.snd).sum : ℝ)) / (den : ℝ) := by
      rw [Finset.sum_div]
      simp [w]
    rw [hrew, sum_weighted_filter img (fun _ => (1 : ℝ)) P]
    congr 1
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => by simp
  have hge : (7 : ℝ) / 3 ≤ ∑ S : Finset (Fin n), w S := by
    rw [hw_tot, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hdenR]
    have hsumR : (7 : ℝ) * (den : ℝ) ≤ 3 * ((P.map Prod.snd).sum : ℝ) := by exact_mod_cast hsum
    linarith
  exact hge.trans (le_csSup (fdn_bddAbove G) ⟨w, hw_nonneg, hw_dom, hw_cov, rfl⟩)

private lemma fdn_ge_of_list {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (L : List (Fin n)) (hlen : L.length = n) (hnodup : L.Nodup)
    (E : List (Fin n × Fin n)) (den : ℕ) (P : List (List (Fin n) × ℕ))
    (hcheck : checkPacking E den P = true)
    (hE : ∀ e ∈ E, G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) :
    (7 : ℝ) / 3 ≤ fdn G := by
  let g : Fin n → Fin n := fun i => L[i.val]'(by omega)
  have hinj : Function.Injective g := by
    intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  let f : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  exact fdn_ge_of_equiv hn G f E den P hcheck hE

/-! ### Part 2: Transport to Fin n and monotonicity -/

private lemma fdn_comap_le {n : ℕ} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Fin n ≃ V) : fdn (G.comap e) ≤ fdn G := by
  have : Nonempty V := ⟨e ⟨0, hn⟩⟩
  refine csSup_le (OMA.R_arxiv_2302_11668_R1.fdn_set_nonempty (G.comap e)) ?_
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  let w' : Finset V → ℝ := fun S => w (S.map e.symm.toEmbedding)
  have hmap_equiv : ∀ S : Finset V, IsDominating (G.comap e) (S.map e.symm.toEmbedding) ↔
      IsDominating G S := by
    intro S
    constructor
    · intro h v
      rcases h (e.symm v) with hv | ⟨u, hu, hadj⟩
      · left
        rcases Finset.mem_map.mp hv with ⟨y, hy, hy'⟩
        have : y = v := e.symm.injective hy'
        exact this ▸ hy
      · right
        rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        simpa [SimpleGraph.comap_adj] using hadj
    · intro h v
      rcases h (e v) with hv | ⟨y, hy, hadj⟩
      · left
        exact Finset.mem_map.mpr ⟨e v, hv, by simp⟩
      · right
        refine ⟨e.symm y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
        simpa [SimpleGraph.comap_adj] using hadj
  have hsum_eq : ∀ f' : Finset (Fin n) → ℝ,
      ∑ S : Finset V, f' (S.map e.symm.toEmbedding) = ∑ S : Finset (Fin n), f' S := by
    intro f'
    refine Fintype.sum_equiv (Equiv.finsetCongr e.symm) _ _ fun S => rfl
  refine le_csSup (fdn_bddAbove G) ⟨w', fun S => hw0 _, fun S hS => hwd _ (mt (hmap_equiv S).mp hS),
    fun v => ?_, (hsum_eq w).symm⟩
  have hv_eq : ∑ S : Finset V, (if v ∈ S then w' S else 0) =
      ∑ S : Finset (Fin n), (if e.symm v ∈ S then w S else 0) := by
    rw [← hsum_eq (fun S => if e.symm v ∈ S then w S else 0)]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hv : v ∈ S <;> simp [hv, w']
  rw [hv_eq]
  exact hcov (e.symm v)

private lemma fdn_mono {n : ℕ} (hn : 0 < n) {H G : SimpleGraph (Fin n)} (hHG : H ≤ G) :
    fdn H ≤ fdn G := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine csSup_le (OMA.R_arxiv_2302_11668_R1.fdn_set_nonempty H) ?_
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  refine le_csSup (fdn_bddAbove G) ⟨w, hw0, fun S hS => hwd S fun hdom => hS fun v => ?_, hcov, rfl⟩
  rcases hdom v with hv | ⟨u, hu, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨u, hu, hHG hadj⟩

/-! ### Part 3: Edge-minimal spanning subgraph and bridge decomposition -/

private lemma deleteEdge_degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (hadj : G.Adj u v) :
    let G' := G.deleteEdges {s(u, v)}
    (∀ w, w ≠ u → w ≠ v → G'.degree w = G.degree w) ∧
    G'.degree u + 1 = G.degree u ∧ G'.degree v + 1 = G.degree v := by
  classical
  intro G'
  have hnb : ∀ w, G'.neighborFinset w =
      if w = u then (G.neighborFinset u).erase v
      else if w = v then (G.neighborFinset v).erase u
      else G.neighborFinset w := by
    intro w
    ext z
    by_cases hwu : w = u
    · rw [if_pos hwu, hwu]
      have hne : u ≠ v := hadj.ne
      simp only [mem_erase, mem_neighborFinset, G', deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun hzv => h2 (Or.inl ⟨trivial, hzv⟩), h1⟩
      · rintro ⟨hzv, h1⟩
        refine ⟨h1, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨huv, _⟩)
        · exact hzv rfl
        · exact hne huv
    · by_cases hwv : w = v
      · rw [if_neg hwu, if_pos hwv, hwv]
        have hne : v ≠ u := hadj.ne.symm
        simp only [mem_erase, mem_neighborFinset, G', deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun hzu => h2 (Or.inr ⟨trivial, hzu⟩), h1⟩
        · rintro ⟨hzu, h1⟩
          refine ⟨h1, ?_⟩
          rintro (⟨hvu, _⟩ | ⟨_, rfl⟩)
          · exact hne hvu
          · exact hzu rfl
      · rw [if_neg hwu, if_neg hwv]
        simp only [mem_neighborFinset, G', deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact And.left
        · intro h1
          refine ⟨h1, ?_⟩
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hwu h
          · exact hwv h
  have hdu : G'.degree u + 1 = G.degree u := by
    simp only [SimpleGraph.degree, hnb u, ite_true]
    exact Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr hadj)
  have hdv : G'.degree v + 1 = G.degree v := by
    have hne : v ≠ u := hadj.ne.symm
    simp only [SimpleGraph.degree, hnb v, hne, ite_false, ite_true]
    exact Finset.card_erase_add_one ((G.mem_neighborFinset v u).mpr hadj.symm)
  refine ⟨fun w hwu hwv => ?_, hdu, hdv⟩
  simp only [SimpleGraph.degree, hnb w, hwu, hwv, ite_false]

private lemma exists_minimal_spanning {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.Connected ∧ (∀ v, 2 ≤ H.degree v) ∧
      ∀ u v, H.Adj u v → 3 ≤ H.degree u → 3 ≤ H.degree v →
        ¬ (H.deleteEdges {s(u, v)}).Connected := by
  classical
  suffices h : ∀ m (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m → G.Connected → (∀ v, 2 ≤ G.degree v) →
      ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
        H ≤ G ∧ H.Connected ∧ (∀ v, 2 ≤ H.degree v) ∧
        ∀ u v, H.Adj u v → 3 ≤ H.degree u → 3 ≤ H.degree v →
          ¬ (H.deleteEdges {s(u, v)}).Connected from
    h G.edgeFinset.card G le_rfl hconn hdeg
  intro m
  induction m with
  | zero =>
    intro G _ hm hc hd
    refine ⟨G, inferInstance, le_rfl, hc, hd, fun u v huv _ _ _ => ?_⟩
    have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
    have := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    omega
  | succ m ih =>
    intro G _ hm hc hd
    by_cases hred : ∃ u v, G.Adj u v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
        (G.deleteEdges {s(u, v)}).Connected
    · rcases hred with ⟨u, v, huv, hdu, hdv, hc'⟩
      let G' := G.deleteEdges {s(u, v)}
      have hle : G' ≤ G := deleteEdges_le _
      have hsub : G'.edgeFinset ⊂ G.edgeFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_iff.mpr fun e he =>
          mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(u, v) ∈ G'.edgeFinset := heq ▸ mem_edgeFinset.mpr huv
        have := (deleteEdges_adj.mp (mem_edgeFinset.mp hmem)).2
        exact this (Set.mem_singleton _)
      have hcard' : G'.edgeFinset.card ≤ m := by
        have := Finset.card_lt_card hsub; omega
      have hdeg' : ∀ w, 2 ≤ G'.degree w := by
        have hdd := deleteEdge_degree_eq G huv
        intro w
        by_cases hwu : w = u
        · rw [hwu]; have : G'.degree u + 1 = G.degree u := hdd.2.1; omega
        · by_cases hwv : w = v
          · rw [hwv]; have : G'.degree v + 1 = G.degree v := hdd.2.2; omega
          · have : G'.degree w = G.degree w := hdd.1 w hwu hwv; rw [this]; exact hd w
      obtain ⟨H, _, hHG', hHc, hHd, hHmin⟩ := ih G' hcard' hc' hdeg'
      exact ⟨H, inferInstance, hHG'.trans hle, hHc, hHd, hHmin⟩
    · push Not at hred
      exact ⟨G, inferInstance, le_rfl, hc, hd, hred⟩

private lemma connected_deleteEdge_of_reachable {n : ℕ} (H : SimpleGraph (Fin n))
    (hconn : H.Connected) {u v : Fin n}
    (hreach : (H.deleteEdges {s(u, v)}).Reachable u v) :
    (H.deleteEdges {s(u, v)}).Connected := by
  let H' := H.deleteEdges {s(u, v)}
  have : Nonempty (Fin n) := hconn.nonempty
  have hstep : ∀ x y, H.Adj x y → H'.Reachable x y := by
    intro x y hxy
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach
      · exact hreach.symm
    · exact Adj.reachable (deleteEdges_adj.mpr ⟨hxy, he⟩)
  have hall : ∀ x y, H.Reachable x y → H'.Reachable x y := by
    intro x y hxy
    obtain ⟨p⟩ := hxy
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  exact ⟨fun x y => hall x y (hconn x y)⟩

private lemma bridge_split {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ w, 2 ≤ H.degree w)
    {u v : Fin n} (huv : H.Adj u v) (hdu : 3 ≤ H.degree u) (hdv : 3 ≤ H.degree v)
    (hbr : ¬ (H.deleteEdges {s(u, v)}).Connected) :
    let H' := H.deleteEdges {s(u, v)}
    ∃ (Cu Cv : Finset (Fin n)),
      u ∈ Cu ∧ v ∈ Cv ∧ Disjoint Cu Cv ∧ Cu ∪ Cv = Finset.univ ∧
      3 ≤ Cu.card ∧ 3 ≤ Cv.card ∧
      (∀ w, 2 ≤ H'.degree w) ∧
      (∀ x ∈ Cu, ∀ y, H'.Adj x y → y ∈ Cu) ∧
      (∀ x ∈ Cv, ∀ y, H'.Adj x y → y ∈ Cv) := by
  classical
  intro H'
  have hnr : ¬ H'.Reachable u v := fun hr => hbr (connected_deleteEdge_of_reachable H hconn hr)
  let Cu : Finset (Fin n) := Finset.univ.filter fun w => H'.Reachable u w
  let Cv : Finset (Fin n) := Finset.univ.filter fun w => H'.Reachable v w
  have huC : u ∈ Cu := by simp [Cu]
  have hvC : v ∈ Cv := by simp [Cv]
  have hdisj : Disjoint Cu Cv := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    simp only [Cu, Cv, mem_filter, mem_univ, true_and] at hwu hwv
    exact hnr (hwu.trans hwv.symm)
  have hcov : Cu ∪ Cv = Finset.univ := by
    ext w
    simp only [mem_union, mem_univ, iff_true, Cu, Cv, mem_filter, true_and]
    obtain ⟨p⟩ := hconn w u
    have hwalk : ∀ {a b : Fin n}, H.Walk a b →
        (H'.Reachable u b ∨ H'.Reachable v b) → (H'.Reachable u a ∨ H'.Reachable v a) := by
      intro a b q hb
      induction q with
      | nil => exact hb
      | @cons x y _ hadj _ ih =>
        by_cases he : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · have hadj' : H'.Adj x y := deleteEdges_adj.mpr ⟨hadj, he⟩
          rcases ih hb with h | h
          · exact Or.inl (h.trans hadj'.symm.reachable)
          · exact Or.inr (h.trans hadj'.symm.reachable)
    exact hwalk p (Or.inl (Reachable.refl _))
  have hdeg' : ∀ w, 2 ≤ H'.degree w := by
    have hdd := deleteEdge_degree_eq H huv
    intro w
    by_cases hwu : w = u
    · rw [hwu]; have : H'.degree u + 1 = H.degree u := hdd.2.1; omega
    · by_cases hwv : w = v
      · rw [hwv]; have : H'.degree v + 1 = H.degree v := hdd.2.2; omega
      · have : H'.degree w = H.degree w := hdd.1 w hwu hwv; rw [this]; exact hdeg w
  have hclU : ∀ x ∈ Cu, ∀ y, H'.Adj x y → y ∈ Cu := by
    intro x hx y hxy
    simp only [Cu, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans hxy.reachable
  have hclV : ∀ x ∈ Cv, ∀ y, H'.Adj x y → y ∈ Cv := by
    intro x hx y hxy
    simp only [Cv, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans hxy.reachable
  have hCu3 : 3 ≤ Cu.card := by
    have hsub : H'.neighborFinset u ⊆ Cu.erase u := by
      intro z hz
      rw [mem_neighborFinset] at hz
      exact mem_erase.mpr ⟨hz.ne.symm, hclU u huC z hz⟩
    have h1 := Finset.card_le_card hsub
    rw [card_erase_of_mem huC] at h1
    have := hdeg' u
    change 2 ≤ (H'.neighborFinset u).card at this
    omega
  have hCv3 : 3 ≤ Cv.card := by
    have hsub : H'.neighborFinset v ⊆ Cv.erase v := by
      intro z hz
      rw [mem_neighborFinset] at hz
      exact mem_erase.mpr ⟨hz.ne.symm, hclV v hvC z hz⟩
    have h1 := Finset.card_le_card hsub
    rw [card_erase_of_mem hvC] at h1
    have := hdeg' v
    change 2 ≤ (H'.neighborFinset v).card at this
    omega
  exact ⟨Cu, Cv, huC, hvC, hdisj, hcov, hCu3, hCv3, hdeg', hclU, hclV⟩

private lemma card_highDeg_le_two {n : ℕ} (hn : n ≤ 7)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ v, 2 ≤ H.degree v)
    (hmin : ∀ u v, H.Adj u v → 3 ≤ H.degree u → 3 ≤ H.degree v →
      ¬ (H.deleteEdges {s(u, v)}).Connected) :
    (Finset.univ.filter fun v => 3 ≤ H.degree v).card ≤ 2 := by
  classical
  let A := Finset.univ.filter fun v => 3 ≤ H.degree v
  let B := Finset.univ.filter fun v => ¬ (3 ≤ H.degree v)
  change A.card ≤ 2
  have hAB : A.card + B.card = n := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : A ∪ B = Finset.univ := by ext v; simp [A, B]; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  by_cases hedge : ∃ u ∈ A, ∃ v ∈ A, H.Adj u v
  · rcases hedge with ⟨u, huA, v, hvA, huv⟩
    have hdu : 3 ≤ H.degree u := (mem_filter.mp huA).2
    have hdv : 3 ≤ H.degree v := (mem_filter.mp hvA).2
    obtain ⟨Cu, Cv, huC, hvC, hdisj, hcov, hCu3, hCv3, hdeg', hclU, hclV⟩ :=
      bridge_split H hconn hdeg huv hdu hdv (hmin u v huv hdu hdv)
    have hsumC : Cu.card + Cv.card = n := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hcov, Finset.card_univ, Fintype.card_fin] at this
      omega
    by_contra hA3
    have hA_ge3 : 3 ≤ A.card := by omega
    have hne_uv : u ≠ v := huv.ne
    have hsub_uv : ({u, v} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hrem : (A \ {u, v}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub_uv, Finset.card_pair hne_uv]
      omega
    obtain ⟨w, hw⟩ := hrem
    have hwA : w ∈ A := (mem_sdiff.mp hw).1
    have hwu : w ≠ u := fun h => (mem_sdiff.mp hw).2 (by simp [h])
    have hwv : w ≠ v := fun h => (mem_sdiff.mp hw).2 (by simp [h])
    have hdw : 3 ≤ H.degree w := (mem_filter.mp hwA).2
    have hside : ∀ (x y : Fin n) (Cx : Finset (Fin n)),
        H.Adj x y → 3 ≤ H.degree x → 3 ≤ H.degree y →
        x ∈ Cx → w ∈ Cx → Cx.card ≤ 4 →
        (∀ z, 2 ≤ (H.deleteEdges {s(x, y)}).degree z) →
        (∀ a ∈ Cx, ∀ b, (H.deleteEdges {s(x, y)}).Adj a b → b ∈ Cx) →
        w ≠ x → w ≠ y → False := by
      intro x y Cx hxy hdx hdy hxC hwC hCx4 hdegX hclX hwx hwy
      let HX := H.deleteEdges {s(x, y)}
      have hdwX : HX.degree w = H.degree w := (deleteEdge_degree_eq H hxy).1 w hwx hwy
      have hsubW : HX.neighborFinset w ⊆ Cx.erase w := by
        intro z hz
        rw [mem_neighborFinset] at hz
        exact mem_erase.mpr ⟨hz.ne.symm, hclX w hwC z hz⟩
      have hcardW : (HX.neighborFinset w).card ≤ (Cx.erase w).card := Finset.card_le_card hsubW
      rw [card_erase_of_mem hwC] at hcardW
      have hdw3 : 3 ≤ (HX.neighborFinset w).card := by
        change 3 ≤ HX.degree w; omega
      have hCx_eq4 : Cx.card = 4 := by omega
      have hnbW_eq : HX.neighborFinset w = Cx.erase w :=
        Finset.eq_of_subset_of_card_le hsubW (by rw [card_erase_of_mem hwC]; omega)
      have hx_in_W : x ∈ HX.neighborFinset w := by
        rw [hnbW_eq]; exact mem_erase.mpr ⟨hwx.symm, hxC⟩
      have hwx_adj : H.Adj x w := (deleteEdges_adj.mp ((HX.mem_neighborFinset w x).mp hx_in_W)).1.symm
      have hsubX : HX.neighborFinset x ⊆ Cx.erase x := by
        intro z hz
        rw [mem_neighborFinset] at hz
        exact mem_erase.mpr ⟨hz.ne.symm, hclX x hxC z hz⟩
      have hdegX_x : 2 ≤ (HX.neighborFinset x).card := hdegX x
      have hne_z : ((HX.neighborFinset x).erase w).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_erase_le (s := HX.neighborFinset x) (a := w)
        by_cases hmw : w ∈ HX.neighborFinset x
        · rw [card_erase_of_mem hmw]; omega
        · rw [erase_eq_of_notMem hmw]; omega
      obtain ⟨z, hz⟩ := hne_z
      have hzw : z ≠ w := (mem_erase.mp hz).1
      have hxz : HX.Adj x z := (HX.mem_neighborFinset x z).mp (mem_erase.mp hz).2
      have hzx : z ≠ x := hxz.ne.symm
      have hzC : z ∈ Cx := hclX x hxC z hxz
      have hwz : HX.Adj w z := (HX.mem_neighborFinset w z).mp (by
        rw [hnbW_eq]; exact mem_erase.mpr ⟨hzw, hzC⟩)
      have hxz_H : H.Adj x z := (deleteEdges_adj.mp hxz).1
      have hzw_H : H.Adj z w := (deleteEdges_adj.mp hwz).1.symm
      have hreach_xw : (H.deleteEdges {s(x, w)}).Reachable x w := by
        have h1 : (H.deleteEdges {s(x, w)}).Adj x z := by
          refine deleteEdges_adj.mpr ⟨hxz_H, ?_⟩
          intro he
          rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, _⟩
          · exact hzw h
          · exact hwx h.symm
        have h2 : (H.deleteEdges {s(x, w)}).Adj z w := by
          refine deleteEdges_adj.mpr ⟨hzw_H, ?_⟩
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
          · exact hzx h
          · exact hzw h
        exact h1.reachable.trans h2.reachable
      exact hmin x w hwx_adj hdx hdw (connected_deleteEdge_of_reachable H hconn hreach_xw)
    have hw_in : w ∈ Cu ∪ Cv := by rw [hcov]; exact mem_univ w
    rcases mem_union.mp hw_in with hwU | hwV
    · exact hside u v Cu huv hdu hdv huC hwU (by omega) hdeg' hclU hwu hwv
    · have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
      exact hside v u Cv huv.symm hdv hdu hvC hwV (by omega)
        (by rw [hswap]; exact hdeg') (by rw [hswap]; exact hclV) hwv hwu
  · push Not at hedge
    have hsum_le : ∑ u ∈ A, H.degree u ≤ ∑ v ∈ B, H.degree v := by
      have hL : ∑ u ∈ A, H.degree u = ∑ u ∈ A, ∑ v ∈ B, if H.Adj u v then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsub : H.neighborFinset u ⊆ B := by
          intro v hv
          rw [mem_neighborFinset] at hv
          rw [mem_filter]
          refine ⟨mem_univ v, fun h3 => hedge u hu v (mem_filter.mpr ⟨mem_univ v, h3⟩) hv⟩
        rw [SimpleGraph.degree, ← Finset.sum_filter]
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext v
        simp only [mem_neighborFinset, mem_filter]
        exact ⟨fun hv => ⟨hsub ((H.mem_neighborFinset u v).mpr hv), hv⟩, fun hv => hv.2⟩
      have hR : ∑ v ∈ B, ∑ u ∈ A, (if H.Adj u v then 1 else 0) ≤ ∑ v ∈ B, H.degree v := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.degree]
        exact Finset.card_le_card fun u hu =>
          (H.mem_neighborFinset v u).mpr (mem_filter.mp hu).2.symm
      rw [hL, Finset.sum_comm]
      exact hR
    have hA_low : 3 * A.card ≤ ∑ u ∈ A, H.degree u := by
      calc 3 * A.card = ∑ _u ∈ A, 3 := by simp [mul_comm]
        _ ≤ ∑ u ∈ A, H.degree u := Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2
    have hB_up : ∑ v ∈ B, H.degree v ≤ 2 * B.card := by
      calc ∑ v ∈ B, H.degree v ≤ ∑ _v ∈ B, 2 := Finset.sum_le_sum fun v hv => by
            have := (mem_filter.mp hv).2; omega
        _ = 2 * B.card := by simp [mul_comm]
    omega

/-! ### Part 4: Verified packings for all 21 minimal subgraphs -/

private lemma case_g3_K3 (G : SimpleGraph (Fin 3)) (L : List (Fin 3))
    (hlen : L.length = 3) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(0,2),(1,2)] : List (Fin 3 × Fin 3)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(0,2),(1,2)] 1
    [([0],1),([1],1),([2],1)] (by decide) hE

private lemma case_g4_K4e (G : SimpleGraph (Fin 4)) (L : List (Fin 4))
    (hlen : L.length = 4) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(0,2),(0,3),(1,2),(1,3)] : List (Fin 4 × Fin 4)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(0,2),(0,3),(1,2),(1,3)] 1
    [([0],1),([1],1),([2,3],1)] (by decide) hE

private lemma case_g5_C5 (G : SimpleGraph (Fin 5)) (L : List (Fin 5))
    (hlen : L.length = 5) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,3),(3,4),(4,0)] : List (Fin 5 × Fin 5)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(1,2),(2,3),(3,4),(4,0)] 2
    [([0,2],1),([0,3],1),([1,3],1),([1,4],1),([2,4],1)] (by decide) hE

private lemma case_g6_C6 (G : SimpleGraph (Fin 6)) (L : List (Fin 6))
    (hlen : L.length = 6) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] 1
    [([0,3],1),([1,4],1),([2,5],1)] (by decide) hE

private lemma case_g7_C7 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)] 3
    [([0,1,4],1),([0,2,5],1),([1,4,5],2),([0,3,6],1),([2,3,6],2)] (by decide) hE

private lemma case_g5_A1_22 (G : SimpleGraph (Fin 5)) (L : List (Fin 5))
    (hlen : L.length = 5) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)] : List (Fin 5 × Fin 5)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)] 1
    [([0],1),([2,3],1),([1,4],1)] (by decide) hE

private lemma case_g6_A1_23 (G : SimpleGraph (Fin 6)) (L : List (Fin 6))
    (hlen : L.length = 6) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,0)] 2
    [([0,3],1),([1,4],1),([2,4],1),([0,5],1),([1,3,5],1)] (by decide) hE

private lemma case_g7_A1_222 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),(0,5),(5,6),(6,0)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),(0,5),(5,6),(6,0)] 1
    [([0],1),([2,4,5],1),([1,3,6],1)] (by decide) hE

private lemma case_g7_A1_24 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6),(6,0)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,6),(6,0)] 2
    [([0,4],1),([0,5],1),([2,4,5],1),([1,3,6],2)] (by decide) hE

private lemma case_g7_A1_33 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)] 3
    [([0,3,4],1),([1,3,5],1),([2,3,5],1),([2,4,5],1),([0,1,6],2),([2,4,6],1)] (by decide) hE

private lemma case_g6_A2_br22 (G : SimpleGraph (Fin 6)) (L : List (Fin 6))
    (hlen : L.length = 6) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(0,2),(2,3),(3,0),(1,4),(4,5),(5,1)] : List (Fin 6 × Fin 6)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,1),(0,2),(2,3),(3,0),(1,4),(4,5),(5,1)] 1
    [([1,3],1),([2,4],1),([0,5],1)] (by decide) hE

private lemma case_g7_A2_br23 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,1),(0,2),(2,3),(3,0),(1,4),(4,5),(5,6),(6,1)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,1),(0,2),(2,3),(3,0),(1,4),(4,5),(5,6),(6,1)] 2
    [([1,3,4],1),([0,5],2),([1,2,6],1),([2,4,6],1)] (by decide) hE

private lemma case_g5_A2_K23 (G : SimpleGraph (Fin 5)) (L : List (Fin 5))
    (hlen : L.length = 5) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)] : List (Fin 5 × Fin 5)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)] 3
    [([1,2],2),([0,3],1),([1,3],1),([0,4],2),([2,3,4],1)] (by decide) hE

private lemma case_g6_A2_K24 (G : SimpleGraph (Fin 6)) (L : List (Fin 6))
    (hlen : L.length = 6) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,5)] : List (Fin 6 × Fin 6)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,5)] 2
    [([1,2],1),([1,3],1),([0,4],1),([0,5],1),([2,3,4,5],1)] (by decide) hE

private lemma case_g6_A2_2ab (G : SimpleGraph (Fin 6)) (L : List (Fin 6))
    (hlen : L.length = 6) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(4,5),(5,1)] : List (Fin 6 × Fin 6)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup [(0,2),(1,2),(0,3),(1,3),(0,4),(4,5),(5,1)] 2
    [([0,1],1),([1,4],1),([2,3,4],1),([0,5],1),([2,3,5],1)] (by decide) hE

private lemma case_g7_A2_K25 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(0,6),(1,6)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(0,6),(1,6)] 5
    [([1,2],2),([1,3],2),([0,4],1),([1,4],1),([0,5],2),([0,6],2),([2,3,4,5,6],3)] (by decide) hE

private lemma case_g7_A2_3ab (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(5,6),(6,1)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(5,6),(6,1)] 2
    [([0,1],1),([1,5],1),([2,3,4,5],1),([0,6],1),([2,3,4,6],1)] (by decide) hE

private lemma case_g7_A2_3aa (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(5,6),(6,0)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(5,6),(6,0)] 3
    [([0,2],1),([0,3],1),([0,4],1),([1,5],1),([2,3,4,5],2),([1,6],2)] (by decide) hE

private lemma case_g7_A2_2ab3 (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(1,3),(0,4),(4,5),(5,6),(6,1)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(1,3),(0,4),(4,5),(5,6),(6,1)] 1
    [([1,4],1),([2,3,5],1),([0,6],1)] (by decide) hE

private lemma case_g7_A2_1aabb (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(3,4),(4,0),(1,5),(5,6),(6,1)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(3,4),(4,0),(1,5),(5,6),(6,1)] 1
    [([1,4],1),([2,3,5],1),([0,6],1)] (by decide) hE

private lemma case_g7_A2_1abab (G : SimpleGraph (Fin 7)) (L : List (Fin 7))
    (hlen : L.length = 7) (hnodup : L.Nodup)
    (hE : ∀ e ∈ ([(0,2),(1,2),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)] : List (Fin 7 × Fin 7)),
      G.Adj (L[e.1.val]'(by omega)) (L[e.2.val]'(by omega))) : (7 : ℝ) / 3 ≤ fdn G :=
  fdn_ge_of_list (by decide) G L hlen hnodup
    [(0,2),(1,2),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)] 2
    [([0,1],1),([2,4,5],2),([0,3,6],1),([1,3,6],1)] (by decide) hE

/-! ### Part 5: Structural extraction helpers -/

private lemma other_neighbor_of_deg2 {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {v u : Fin n} (hd : H.degree v = 2) (hvu : H.Adj v u) :
    ∃ w : Fin n, w ≠ u ∧ H.Adj v w ∧ ∀ z, H.Adj v z → z = u ∨ z = w := by
  have hmem : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr hvu
  have hcard : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hmem]; change H.degree v - 1 = 1; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hwm : w ∈ (H.neighborFinset v).erase u := by rw [hw]; exact mem_singleton_self w
  refine ⟨w, (mem_erase.mp hwm).1, (H.mem_neighborFinset v w).mp (mem_erase.mp hwm).2, fun z hz => ?_⟩
  by_cases hzu : z = u
  · exact Or.inl hzu
  · right
    have : z ∈ (H.neighborFinset v).erase u := mem_erase.mpr ⟨hzu, (H.mem_neighborFinset v z).mpr hz⟩
    rw [hw, mem_singleton] at this
    exact this

private lemma degree2_neighbors_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {v u w : Fin n} (hd : H.degree v = 2) (huv : H.Adj v u) (hvw : H.Adj v w) (huw : u ≠ w) :
    ∀ z, H.Adj v z → z = u ∨ z = w := by
  have hsub : ({u, w} : Finset (Fin n)) ⊆ H.neighborFinset v := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (H.mem_neighborFinset ..).mpr ‹_›
  have heq : ({u, w} : Finset (Fin n)) = H.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_pair huw]; change H.degree v ≤ 2; omega)
  intro z hz
  have : z ∈ ({u, w} : Finset (Fin n)) := heq ▸ (H.mem_neighborFinset v z).mpr hz
  simpa using this

private lemma card_eq_three_elems {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp (show (s.erase a).card = 2 by
    rw [card_erase_of_mem ha]; omega)
  have hab : a ≠ b := (mem_erase.mp (hbc_eq ▸ by simp : b ∈ s.erase a)).1.symm
  have hac : a ≠ c := (mem_erase.mp (hbc_eq ▸ by simp : c ∈ s.erase a)).1.symm
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [← insert_erase ha, hbc_eq]

private lemma card_eq_four_elems {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, c, d, hbc, hbd, hcd, h3⟩ := card_eq_three_elems (show (s.erase a).card = 3 by
    rw [card_erase_of_mem ha]; omega)
  have hab : a ≠ b := (mem_erase.mp (h3 ▸ by simp : b ∈ s.erase a)).1.symm
  have hac : a ≠ c := (mem_erase.mp (h3 ▸ by simp : c ∈ s.erase a)).1.symm
  have had : a ≠ d := (mem_erase.mp (h3 ▸ by simp : d ∈ s.erase a)).1.symm
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, h3]

private lemma card_eq_five_elems {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 5) :
    ∃ a b c d e,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      s = {a, b, c, d, e} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, h4⟩ := card_eq_four_elems (show (s.erase a).card = 4 by
    rw [card_erase_of_mem ha]; omega)
  have hab : a ≠ b := (mem_erase.mp (h4 ▸ by simp : b ∈ s.erase a)).1.symm
  have hac : a ≠ c := (mem_erase.mp (h4 ▸ by simp : c ∈ s.erase a)).1.symm
  have had : a ≠ d := (mem_erase.mp (h4 ▸ by simp : d ∈ s.erase a)).1.symm
  have hae : a ≠ e := (mem_erase.mp (h4 ▸ by simp : e ∈ s.erase a)).1.symm
  refine ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, ?_⟩
  rw [← insert_erase ha, h4]

/-! ### Part 6: Cases n = 3 and n = 4 -/

private lemma solve_n3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) : (7 : ℝ) / 3 ≤ fdn G := by
  have hadj : ∀ u v : Fin 3, u ≠ v → G.Adj u v := by
    intro u v huv
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
      mem_erase.mpr ⟨((G.mem_neighborFinset u z).mp hz).ne.symm, mem_univ z⟩
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
        exact hdeg u)
    exact (G.mem_neighborFinset u v).mp (heq ▸ mem_erase.mpr ⟨huv.symm, mem_univ v⟩)
  exact case_g3_K3 G [0, 1, 2] rfl (by decide) fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact hadj _ _ (by decide)

private lemma solve_n4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hnotC4 : ¬ ∀ v, G.degree v = 2) :
    (7 : ℝ) / 3 ≤ fdn G := by
  push Not at hnotC4
  obtain ⟨a, ha_ne2⟩ := hnotC4
  have hda : 3 ≤ G.degree a := by have := hdeg a; omega
  have ha_all : ∀ x : Fin 4, x ≠ a → G.Adj a x := by
    intro x hxa
    have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := fun z hz =>
      mem_erase.mpr ⟨((G.mem_neighborFinset a z).mp hz).ne.symm, mem_univ z⟩
    have heq : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; exact hda)
    exact (G.mem_neighborFinset a x).mp (heq ▸ mem_erase.mpr ⟨hxa, mem_univ x⟩)
  obtain ⟨b, c, d, hbc, hbd, hcd, h3⟩ := card_eq_three_elems (show (Finset.univ.erase a).card = 3 by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin])
  have hab : a ≠ b := (mem_erase.mp (h3 ▸ by simp : b ∈ Finset.univ.erase a)).1.symm
  have hac : a ≠ c := (mem_erase.mp (h3 ▸ by simp : c ∈ Finset.univ.erase a)).1.symm
  have had : a ≠ d := (mem_erase.mp (h3 ▸ by simp : d ∈ Finset.univ.erase a)).1.symm
  have hnb_in : ∀ x ∈ ({b, c, d} : Finset (Fin 4)), ∃ y ∈ ({b, c, d} : Finset (Fin 4)), G.Adj x y := by
    intro x hx
    have hne : ((G.neighborFinset x).erase a).Nonempty := by
      rw [← Finset.card_pos]
      have hx2 := hdeg x
      by_cases hma : a ∈ G.neighborFinset x
      · rw [card_erase_of_mem hma]; change 0 < G.degree x - 1; omega
      · rw [erase_eq_of_notMem hma]; change 0 < G.degree x; omega
    obtain ⟨y, hy⟩ := hne
    have hya : y ≠ a := (mem_erase.mp hy).1
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_erase.mp hy).2
    refine ⟨y, ?_, hxy⟩
    have : y ∈ Finset.univ.erase a := mem_erase.mpr ⟨hya, mem_univ y⟩
    rwa [h3] at this
  have hpair : ∃ x y z, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.Adj x y ∧ G.Adj x z := by
    obtain ⟨y, hy, hby⟩ := hnb_in b (by simp)
    obtain ⟨z, hz, hdz⟩ := hnb_in d (by simp)
    simp only [mem_insert, mem_singleton] at hy hz
    rcases hy with hy | hy | hy
    · subst y; exact (hby.ne rfl).elim
    · subst y
      rcases hz with hz | hz | hz
      · subst z; exact ⟨b, c, d, hab, hac, had, hbc, hbd, hcd, hby, hdz.symm⟩
      · subst z; exact ⟨c, b, d, hac, hab, had, hbc.symm, hcd, hbd, hby.symm, hdz.symm⟩
      · subst z; exact (hdz.ne rfl).elim
    · subst y
      rcases hz with hz | hz | hz
      · subst z
        obtain ⟨w, hw, hcw⟩ := hnb_in c (by simp)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw
        · subst w; exact ⟨b, c, d, hab, hac, had, hbc, hbd, hcd, hcw.symm, hby⟩
        · subst w; exact (hcw.ne rfl).elim
        · subst w; exact ⟨d, b, c, had, hab, hac, hbd.symm, hcd.symm, hbc, hby.symm, hcw.symm⟩
      · subst z; exact ⟨d, b, c, had, hab, hac, hbd.symm, hcd.symm, hbc, hby.symm, hdz⟩
      · subst z; exact (hdz.ne rfl).elim
  obtain ⟨x, y, z, hax, hay, haz, hxy, hxz, hyz, hadj1, hadj2⟩ := hpair
  refine case_g4_K4e G [a, x, y, z] rfl (by simp [hax, hay, haz, hxy, hxz, hyz]) fun e he => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ha_all x hax.symm
  · exact ha_all y hay.symm
  · exact ha_all z haz.symm
  · exact hadj1
  · exact hadj2

/-! ### Part 7: Case |A| = 0 (2-regular connected graphs C_5, C_6, C_7) -/

private lemma solve_A0 {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg2 : ∀ v, H.degree v = 2) :
    (7 : ℝ) / 3 ≤ fdn H := by
  classical
  let P : ℕ → Prop := fun k => ∃ L : List (Fin n), L.length = k ∧ L.Nodup ∧ L.IsChain H.Adj
  let k := Nat.findGreatest P n
  have hP1 : P 1 := ⟨[⟨0, by omega⟩], rfl, by simp, by simp⟩
  have hk_le : k ≤ n := Nat.findGreatest_le n
  have hk_ge1 : 1 ≤ k := Nat.le_findGreatest (by omega) hP1
  have hPk : P k := Nat.findGreatest_spec (m := 1) (by omega) hP1
  obtain ⟨L, hLlen, hLnodup, hLchain⟩ := hPk
  have hmax : ∀ x : Fin n, x ∉ L → ¬ H.Adj (L[k - 1]'(by omega)) x := by
    intro x hx hadj
    have hk_lt : k < n := by
      have hcard : L.toFinset.card = k := by rw [List.toFinset_card_of_nodup hLnodup, hLlen]
      have hsub : L.toFinset ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => hx (List.mem_toFinset.mp (heq ▸ mem_univ x))⟩
      have := Finset.card_lt_card hsub
      rw [hcard, card_univ, Fintype.card_fin] at this
      exact this
    have hPk1 : P (k + 1) := by
      refine ⟨L ++ [x], by simp [hLlen], ?_, ?_⟩
      · rw [List.nodup_append]; exact ⟨hLnodup, by simp, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun h => hx (h ▸ ha)⟩
      · rw [List.isChain_append]
        refine ⟨hLchain, by simp, fun a ha b hb => ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
        have hlast : L.getLast? = some (L[k - 1]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          simp [hLlen, List.getElem?_eq_getElem (show k - 1 < L.length by omega)]
        rw [hlast, Option.mem_def, Option.some.injEq] at ha
        subst ha; exact hadj
    have := Nat.le_findGreatest (show k + 1 ≤ n by omega) hPk1
    omega
  have hnb_last : ∀ x : Fin n, H.Adj (L[k - 1]'(by omega)) x → x ∈ L := fun x hx => by
    by_contra hnx; exact hmax x hnx hx
  have hk_ge3 : 3 ≤ k := by
    by_contra hklt
    have hw := hdeg2 (L[k - 1]'(by omega))
    have hsub : H.neighborFinset (L[k - 1]'(by omega)) ⊆ L.toFinset.erase (L[k - 1]'(by omega)) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      exact mem_erase.mpr ⟨hz.ne.symm, List.mem_toFinset.mpr (hnb_last z hz)⟩
    have hle := Finset.card_le_card hsub
    rw [card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem _)),
      List.toFinset_card_of_nodup hLnodup] at hle
    change (H.neighborFinset (L[k - 1]'(by omega))).card = 2 at hw
    omega
  have hchain_idx : ∀ i (hi : i + 1 < k), H.Adj (L[i]'(by omega)) (L[i + 1]'(by omega)) := by
    intro i hi
    exact (List.isChain_iff_getElem.mp hLchain) i (by omega)
  have hpred : H.Adj (L[k - 1]'(by omega)) (L[k - 2]'(by omega)) := by
    simpa [show k - 2 + 1 = k - 1 by omega] using (hchain_idx (k - 2) (by omega)).symm
  obtain ⟨x, hx_ne, hwx, _⟩ := other_neighbor_of_deg2 H (hdeg2 (L[k - 1]'(by omega))) hpred
  have hxL : x ∈ L := hnb_last x hwx
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxL
  have hidx0 : idx = 0 := by
    by_contra hne0
    have hidx_ne_last : idx ≠ k - 1 := fun h => by simp [h] at hwx
    have hidx_ne_prev : idx ≠ k - 2 := fun h => hx_ne (by simp [h])
    have hidx_lt : idx + 1 < k - 1 := by omega
    have h1 : H.Adj (L[idx]'hidx) (L[idx - 1]'(by omega)) := by
      simpa [show idx - 1 + 1 = idx by omega] using (hchain_idx (idx - 1) (by omega)).symm
    have h2 : H.Adj (L[idx]'hidx) (L[idx + 1]'(by omega)) := hchain_idx idx (by omega)
    have h3 : H.Adj (L[idx]'hidx) (L[k - 1]'(by omega)) := hwx.symm
    have h12 : L[idx - 1]'(by omega) ≠ L[idx + 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hLnodup).mp h; omega
    have h13 : L[idx - 1]'(by omega) ≠ L[k - 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hLnodup).mp h; omega
    have h23 : L[idx + 1]'(by omega) ≠ L[k - 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hLnodup).mp h; omega
    have hsub3 : ({L[idx - 1]'(by omega), L[idx + 1]'(by omega), L[k - 1]'(by omega)} : Finset (Fin n)) ⊆
        H.neighborFinset (L[idx]'hidx) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (H.mem_neighborFinset ..).mpr ‹_›
    have hcard3 := Finset.card_le_card hsub3
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hcard3
    have := hdeg2 (L[idx]'hidx)
    change (H.neighborFinset (L[idx]'hidx)).card = 2 at this
    omega
  have hwrap : H.Adj (L[k - 1]'(by omega)) (L[0]'(by omega)) := by simpa [hidx0] using hwx
  have hclosed : ∀ z ∈ L, ∀ y, H.Adj z y → y ∈ L := by
    intro z hz y hzy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    by_cases hj0 : j = 0
    · subst hj0
      have hne : L[1]'(by omega) ≠ L[k - 1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hLnodup).mp h; omega
      rcases degree2_neighbors_eq H (hdeg2 _) (hchain_idx 0 (by omega)) hwrap.symm hne y hzy with rfl | rfl <;>
        exact List.getElem_mem _
    · by_cases hjl : j = k - 1
      · subst hjl
        have hne : L[k - 2]'(by omega) ≠ L[0]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hLnodup).mp h; omega
        rcases degree2_neighbors_eq H (hdeg2 _) hpred hwrap hne y hzy with rfl | rfl <;>
          exact List.getElem_mem _
      · have hne : L[j - 1]'(by omega) ≠ L[j + 1]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hLnodup).mp h; omega
        have hprev_j : H.Adj (L[j]'hj) (L[j - 1]'(by omega)) := by
          simpa [show j - 1 + 1 = j by omega] using (hchain_idx (j - 1) (by omega)).symm
        rcases degree2_neighbors_eq H (hdeg2 _) hprev_j
            (hchain_idx j (by omega)) hne y hzy with rfl | rfl <;>
          exact List.getElem_mem _
  have hall : ∀ y : Fin n, y ∈ L := by
    intro y
    obtain ⟨p⟩ := hconn (L[0]'(by omega)) y
    have hwalk : ∀ {a b : Fin n}, H.Walk a b → a ∈ L → b ∈ L := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
    exact hwalk p (List.getElem_mem _)
  have hk_eq : k = n := by
    have hto : L.toFinset = Finset.univ := by ext y; simp [hall y]
    have := List.toFinset_card_of_nodup hLnodup
    rw [hto, card_univ, Fintype.card_fin, hLlen] at this
    exact this.symm
  have hLlen' : L.length = n := hLlen.trans hk_eq
  have hwrap' : H.Adj (L[n - 1]'(by omega)) (L[0]'(by omega)) := by simpa [hk_eq] using hwrap
  have hcyc : ∀ i (hi : i + 1 < n), H.Adj (L[i]'(by omega)) (L[i + 1]'(by omega)) :=
    fun i hi => hchain_idx i (by omega)
  have hfin : ∀ (m : ℕ) (_ : 5 ≤ m) (_ : m ≤ 7) (G : SimpleGraph (Fin m)) (M : List (Fin m))
      (_ : M.length = m), M.Nodup →
      (∀ i (hi : i + 1 < m), G.Adj (M[i]'(by omega)) (M[i + 1]'(by omega))) →
      G.Adj (M[m - 1]'(by omega)) (M[0]'(by omega)) → (7 : ℝ) / 3 ≤ fdn G := by
    intro m hm5 hm7 G M hMl hMnd hMc hMw
    interval_cases m
    · refine case_g5_C5 G M hMl hMnd fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hMc 0 (by omega)
      · exact hMc 1 (by omega)
      · exact hMc 2 (by omega)
      · exact hMc 3 (by omega)
      · exact hMw
    · refine case_g6_C6 G M hMl hMnd fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hMc 0 (by omega)
      · exact hMc 1 (by omega)
      · exact hMc 2 (by omega)
      · exact hMc 3 (by omega)
      · exact hMc 4 (by omega)
      · exact hMw
    · refine case_g7_C7 G M hMl hMnd fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hMc 0 (by omega)
      · exact hMc 1 (by omega)
      · exact hMc 2 (by omega)
      · exact hMc 3 (by omega)
      · exact hMc 4 (by omega)
      · exact hMc 5 (by omega)
      · exact hMw
  exact hfin n hn5 hn7 H L hLlen' hLnodup hcyc hwrap'

/-! ### Part 8: Case |A| = 1 (one vertex of degree >= 3, rest degree 2) -/

private lemma trace_ear_A1 {n : ℕ} (hn7 : n ≤ 7)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {a : Fin n} (hda : 3 ≤ H.degree a) (hdeg2 : ∀ v, v ≠ a → H.degree v = 2)
    {x : Fin n} (hax : H.Adj a x) :
    ∃ (P : List (Fin n)) (_ : P.length = 2 ∨ P.length = 3 ∨ P.length = 4),
      P.Nodup ∧ a ∉ P ∧ P[0]'(by omega) = x ∧
      H.Adj a (P[P.length - 1]'(by omega)) ∧
      (∀ i (hi : i + 1 < P.length), H.Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) ∧
      (∀ z ∈ P, ∀ y, H.Adj z y → y = a ∨ y ∈ P) ∧
      (∀ z ∈ P, H.Adj a z → z = x ∨ z = P[P.length - 1]'(by omega)) := by
  have hxa : x ≠ a := hax.ne.symm
  obtain ⟨x1, hx1a, hxx1, hnbx⟩ := other_neighbor_of_deg2 H (hdeg2 x hxa) hax.symm
  have hxx1_ne : x ≠ x1 := hxx1.ne
  by_cases ha1 : H.Adj a x1
  · refine ⟨[x, x1], Or.inl rfl, by simp [hxx1_ne], by simp [hxa.symm, hx1a.symm], rfl,
      by simpa using ha1, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this; simpa using hxx1
    · intro z hz y hzy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · subst z; rcases hnbx y hzy with rfl | rfl <;> simp
      · subst z; rcases degree2_neighbors_eq H (hdeg2 x1 hx1a) ha1.symm hxx1.symm hxa.symm y hzy with rfl | rfl <;> simp
    · intro z hz _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz
  · obtain ⟨x2, hx2x, hx1x2, hnbx1⟩ := other_neighbor_of_deg2 H (hdeg2 x1 hx1a) hxx1.symm
    have hx2a : x2 ≠ a := fun h => ha1 (h ▸ hx1x2).symm
    have hx1x2_ne : x1 ≠ x2 := hx1x2.ne
    by_cases ha2 : H.Adj a x2
    · refine ⟨[x, x1, x2], Or.inr (Or.inl rfl), by simp [hxx1_ne, hx2x.symm, hx1x2_ne],
        by simp [hxa.symm, hx1a.symm, hx2a.symm], rfl, by simpa using ha2, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl
        · simpa using hxx1
        · simpa using hx1x2
      · intro z hz y hzy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | hz | hz
        · subst z; rcases hnbx y hzy with rfl | rfl <;> simp
        · subst z; rcases hnbx1 y hzy with rfl | rfl <;> simp
        · subst z; rcases degree2_neighbors_eq H (hdeg2 x2 hx2a) ha2.symm hx1x2.symm hx1a.symm y hzy with rfl | rfl <;> simp
      · intro z hz haz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | hz | hz
        · subst z; exact Or.inl rfl
        · subst z; exact (ha1 haz).elim
        · subst z; exact Or.inr rfl
    · obtain ⟨x3, hx3x1, hx2x3, hnbx2⟩ := other_neighbor_of_deg2 H (hdeg2 x2 hx2a) hx1x2.symm
      have hx3a : x3 ≠ a := fun h => ha2 (h ▸ hx2x3).symm
      have hx3x : x3 ≠ x := fun h => by
        subst h
        rcases hnbx x2 hx2x3.symm with rfl | h'
        · exact hx2a rfl
        · exact hx1x2_ne h'.symm
      have hx2x3_ne : x2 ≠ x3 := hx2x3.ne
      by_cases ha3 : H.Adj a x3
      · refine ⟨[x, x1, x2, x3], Or.inr (Or.inr rfl),
          by simp [hxx1_ne, hx2x.symm, hx3x.symm, hx1x2_ne, hx3x1.symm, hx2x3_ne],
          by simp [hxa.symm, hx1a.symm, hx2a.symm, hx3a.symm], rfl, by simpa using ha3, ?_, ?_, ?_⟩
        · intro i hi
          simp only [List.length_cons, List.length_nil] at hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl
          · simpa using hxx1
          · simpa using hx1x2
          · simpa using hx2x3
        · intro z hz y hzy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with hz | hz | hz | hz
          · subst z; rcases hnbx y hzy with rfl | rfl <;> simp
          · subst z; rcases hnbx1 y hzy with rfl | rfl <;> simp
          · subst z; rcases hnbx2 y hzy with rfl | rfl <;> simp
          · subst z; rcases degree2_neighbors_eq H (hdeg2 x3 hx3a) ha3.symm hx2x3.symm hx2a.symm y hzy with rfl | rfl <;> simp
        · intro z hz haz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with hz | hz | hz | hz
          · subst z; exact Or.inl rfl
          · subst z; exact (ha1 haz).elim
          · subst z; exact (ha2 haz).elim
          · subst z; exact Or.inr rfl
      · -- Show this case is impossible when n <= 7 and deg(a) >= 3
        exfalso
        obtain ⟨x4, hx4x2, hx3x4, hnbx3⟩ := other_neighbor_of_deg2 H (hdeg2 x3 hx3a) hx2x3.symm
        have hx4a : x4 ≠ a := fun h => ha3 (h ▸ hx3x4).symm
        have hx4x : x4 ≠ x := fun h => by
          subst h; rcases hnbx x3 hx3x4.symm with rfl | h'
          · exact hx3a rfl
          · exact hx3x1 h'
        have hx4x1 : x4 ≠ x1 := fun h => by
          subst h; rcases hnbx1 x3 hx3x4.symm with rfl | h'
          · exact hx3x rfl
          · exact hx2x3_ne h'.symm
        have hx3x4_ne : x3 ≠ x4 := hx3x4.ne
        -- a has at least 3 neighbors; only x and possibly x4 are in {a,x,x1,x2,x3,x4}
        let S6 : Finset (Fin n) := {a, x, x1, x2, x3, x4}
        have hS6_card : S6.card = 6 := by
          simp only [S6]
          rw [card_insert_of_notMem (by simp [hxa.symm, hx1a.symm, hx2a.symm, hx3a.symm, hx4a.symm]),
              card_insert_of_notMem (by simp [hxx1_ne, hx2x.symm, hx3x.symm, hx4x.symm]),
              card_insert_of_notMem (by simp [hx1x2_ne, hx3x1.symm, hx4x1.symm]),
              card_insert_of_notMem (by simp [hx2x3_ne, hx4x2.symm]),
              card_pair hx3x4_ne]
        have hna_in : (H.neighborFinset a ∩ S6) ⊆ {x, x4} := by
          intro z hz
          have haz : H.Adj a z := (H.mem_neighborFinset a z).mp (mem_inter.mp hz).1
          have hzS : z ∈ S6 := (mem_inter.mp hz).2
          simp only [S6, mem_insert, mem_singleton] at hzS
          rcases hzS with hzS | hzS | hzS | hzS | hzS | hzS
          · subst z; exact (haz.ne rfl).elim
          · subst z; simp
          · subst z; exact (ha1 haz).elim
          · subst z; exact (ha2 haz).elim
          · subst z; exact (ha3 haz).elim
          · subst z; simp
        have hrem_ne : (H.neighborFinset a \ S6).Nonempty := by
          rw [← Finset.card_pos]
          have h1 := Finset.card_sdiff_add_card_inter (H.neighborFinset a) S6
          have h2 : (H.neighborFinset a ∩ S6).card ≤ 2 :=
            (Finset.card_le_card hna_in).trans (card_le_two)
          change 3 ≤ (H.neighborFinset a).card at hda
          omega
        obtain ⟨y, hy⟩ := hrem_ne
        have hay : H.Adj a y := (H.mem_neighborFinset a y).mp (mem_sdiff.mp hy).1
        have hyS : y ∉ S6 := (mem_sdiff.mp hy).2
        have hya : y ≠ a := fun h => hyS (h ▸ by simp [S6])
        have hall7 : insert y S6 = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [card_insert_of_notMem hyS, hS6_card, card_univ, Fintype.card_fin]; omega
        obtain ⟨z, hza, hyz, _⟩ := other_neighbor_of_deg2 H (hdeg2 y hya) hay.symm
        have hz_in : z ∈ insert y S6 := hall7 ▸ mem_univ z
        simp only [S6, mem_insert, mem_singleton] at hz_in
        rcases hz_in with hz_in | hz_in | hz_in | hz_in | hz_in | hz_in | hz_in
        · subst z; exact hyz.ne rfl
        · subst z; exact hza rfl
        · subst z; rcases hnbx y hyz.symm with rfl | rfl <;> exact hyS (by simp [S6])
        · subst z; rcases hnbx1 y hyz.symm with rfl | rfl <;> exact hyS (by simp [S6])
        · subst z; rcases hnbx2 y hyz.symm with rfl | rfl <;> exact hyS (by simp [S6])
        · subst z; rcases hnbx3 y hyz.symm with rfl | rfl <;> exact hyS (by simp [S6])
        · subst z -- z = x4, so x4 is adjacent to x3 and y, hence NOT to a!
          have ha4 : ¬ H.Adj a x4 := fun ha4 => by
            have hy_ne_x3 : x3 ≠ y := fun h => hyS (h ▸ by simp [S6])
            rcases degree2_neighbors_eq H (hdeg2 x4 hx4a) hx3x4.symm hyz.symm hy_ne_x3 a ha4.symm with h | h
            · exact hx3a h.symm
            · exact hya h.symm
          have hna_sub : H.neighborFinset a ⊆ {x, y} := by
            intro w hw
            have haw : H.Adj a w := (H.mem_neighborFinset a w).mp hw
            have hw_in : w ∈ insert y S6 := hall7 ▸ mem_univ w
            simp only [S6, mem_insert, mem_singleton] at hw_in
            rcases hw_in with hw_in | hw_in | hw_in | hw_in | hw_in | hw_in | hw_in
            · subst w; simp
            · subst w; exact (haw.ne rfl).elim
            · subst w; simp
            · subst w; exact (ha1 haw).elim
            · subst w; exact (ha2 haw).elim
            · subst w; exact (ha3 haw).elim
            · subst w; exact (ha4 haw).elim
          have hle2 := (Finset.card_le_card hna_sub).trans card_le_two
          change 3 ≤ (H.neighborFinset a).card at hda
          omega

private lemma solve_A1 {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (a : Fin n) (hda : 3 ≤ H.degree a) (hdeg2 : ∀ v, v ≠ a → H.degree v = 2) :
    (7 : ℝ) / 3 ≤ fdn H := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by change 0 < H.degree a; omega : 0 < (H.neighborFinset a).card)
  have hax : H.Adj a x := (H.mem_neighborFinset a x).mp hx
  obtain ⟨P1, hL1, hnd1, ha1, h01, he1, hc1, hcl1, ha_only1⟩ :=
    trace_ear_A1 hn7 H hda hdeg2 hax
  -- Find a neighbor y of a outside P1
  have hna_P1 : (H.neighborFinset a ∩ P1.toFinset) ⊆ {x, P1[P1.length - 1]'(by omega)} := by
    intro z hz
    have haz := (H.mem_neighborFinset a z).mp (mem_inter.mp hz).1
    have hzP := List.mem_toFinset.mp (mem_inter.mp hz).2
    rcases ha_only1 z hzP haz with rfl | rfl <;> simp
  have hy_ne : (H.neighborFinset a \ P1.toFinset).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter (H.neighborFinset a) P1.toFinset
    have h2 := (Finset.card_le_card hna_P1).trans card_le_two
    change 3 ≤ (H.neighborFinset a).card at hda
    omega
  obtain ⟨y, hy⟩ := hy_ne
  have hay : H.Adj a y := (H.mem_neighborFinset a y).mp (mem_sdiff.mp hy).1
  have hyP1 : y ∉ P1 := fun h => (mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h)
  obtain ⟨P2, hL2, hnd2, ha2, h02, he2, hc2, hcl2, _⟩ :=
    trace_ear_A1 hn7 H hda hdeg2 hay
  -- P1 and P2 are disjoint
  have hdisj12 : ∀ z ∈ P2, z ∉ P1 := by
    suffices hidx_disj : ∀ idx (hidx : idx < P2.length), P2[idx]'hidx ∉ P1 by
      intro z hz
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
      exact hidx_disj idx hidx
    intro idx
    induction idx with
    | zero => intro _; simpa [h02] using hyP1
    | succ j ih =>
      intro hidx hmem
      have hadj : H.Adj (P2[j + 1]'hidx) (P2[j]'(by omega)) := (hc2 j (by omega)).symm
      rcases hcl1 _ hmem _ hadj with heq | hmem'
      · exact ha2 (heq ▸ List.getElem_mem _)
      · exact ih (by omega) hmem'
  have hnd12 : (a :: (P1 ++ P2)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, hnd1, hnd2, fun u hu v hv huv => hdisj12 v hv (huv ▸ hu)⟩
    rcases List.mem_append.mp h with h | h
    · exact ha1 h
    · exact ha2 h
  have hlen12_le : 1 + P1.length + P2.length ≤ n := by
    have hcard := List.toFinset_card_of_nodup hnd12
    have hle : (a :: (P1 ++ P2)).toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simp only [List.length_cons, List.length_append, Fintype.card_fin] at hcard hle
    omega
  -- Helper for (2, 2) on n=5, (2, 3) on n=6, (2, 4) or (3, 3) on n=7
  have hpair_sym : ∀ (Q1 Q2 : List (Fin n))
      (_ : Q1.length = 2 ∨ Q1.length = 3 ∨ Q1.length = 4)
      (_ : Q2.length = 2 ∨ Q2.length = 3 ∨ Q2.length = 4),
      (a :: (Q1 ++ Q2)).Nodup →
      H.Adj a (Q1[0]'(by omega)) → H.Adj a (Q1[Q1.length - 1]'(by omega)) →
      (∀ i (hi : i + 1 < Q1.length), H.Adj (Q1[i]'(by omega)) (Q1[i + 1]'(by omega))) →
      H.Adj a (Q2[0]'(by omega)) → H.Adj a (Q2[Q2.length - 1]'(by omega)) →
      (∀ i (hi : i + 1 < Q2.length), H.Adj (Q2[i]'(by omega)) (Q2[i + 1]'(by omega))) →
      Q1.length ≤ Q2.length → 1 + Q1.length + Q2.length = n → (7 : ℝ) / 3 ≤ fdn H := by
    intro Q1 Q2 hq1 hq2 hndQ hq1_0 hq1_e hq1_c hq2_0 hq2_e hq2_c hleQ htotQ
    have hlenQ : (a :: (Q1 ++ Q2)).length = n := by simp; omega
    rcases hq1 with hq1 | hq1 | hq1 <;> rcases hq2 with hq2 | hq2 | hq2 <;> try omega
    · -- (2, 2), n = 5
      have hn5' : n = 5 := by omega
      subst hn5'
      rcases Q1 with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hq1
      rcases Q2 with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hq2
      refine case_g5_A1_22 H [a, u0, u1, v0, v1] rfl (by simpa using hndQ) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hq1_0
      · simpa using hq1_c 0 (by simp)
      · simpa using hq1_e.symm
      · simpa using hq2_0
      · simpa using hq2_c 0 (by simp)
      · simpa using hq2_e.symm
    · -- (2, 3), n = 6
      have hn6' : n = 6 := by omega
      subst hn6'
      rcases Q1 with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hq1
      rcases Q2 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hq2
      refine case_g6_A1_23 H [a, u0, u1, v0, v1, v2] rfl (by simpa using hndQ) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hq1_0
      · simpa using hq1_c 0 (by simp)
      · simpa using hq1_e.symm
      · simpa using hq2_0
      · simpa using hq2_c 0 (by simp)
      · simpa using hq2_c 1 (by simp)
      · simpa using hq2_e.symm
    · -- (2, 4), n = 7
      have hn7' : n = 7 := by omega
      subst hn7'
      rcases Q1 with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hq1
      rcases Q2 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hq2
      refine case_g7_A1_24 H [a, u0, u1, v0, v1, v2, v3] rfl (by simpa using hndQ) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hq1_0
      · simpa using hq1_c 0 (by simp)
      · simpa using hq1_e.symm
      · simpa using hq2_0
      · simpa using hq2_c 0 (by simp)
      · simpa using hq2_c 1 (by simp)
      · simpa using hq2_c 2 (by simp)
      · simpa using hq2_e.symm
    · -- (3, 3), n = 7
      have hn7' : n = 7 := by omega
      subst hn7'
      rcases Q1 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | _⟩⟩⟩ <;> simp at hq1
      rcases Q2 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hq2
      refine case_g7_A1_33 H [a, u0, u1, u2, v0, v1, v2] rfl (by simpa using hndQ) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hq1_0
      · simpa using hq1_c 0 (by simp)
      · simpa using hq1_c 1 (by simp)
      · simpa using hq1_e.symm
      · simpa using hq2_0
      · simpa using hq2_c 0 (by simp)
      · simpa using hq2_c 1 (by simp)
      · simpa using hq2_e.symm
  by_cases hfull : 1 + P1.length + P2.length = n
  · by_cases hord : P1.length ≤ P2.length
    · exact hpair_sym P1 P2 hL1 hL2 hnd12 (h01.symm ▸ hax) he1 hc1 (h02.symm ▸ hay) he2 hc2 hord hfull
    · have hnd21 : (a :: (P2 ++ P1)).Nodup := by
        rw [List.nodup_cons, List.nodup_append] at hnd12 ⊢
        refine ⟨fun h => hnd12.1 (List.mem_append.mpr (List.mem_append.mp h).symm),
          hnd12.2.2.1, hnd12.2.1, fun u hu v hv h => hnd12.2.2.2 v hv u hu h.symm⟩
      exact hpair_sym P2 P1 hL2 hL1 hnd21 (h02.symm ▸ hay) he2 hc2 (h01.symm ▸ hax) he1 hc1
        (by omega) (by omega)
  · -- Remaining vertices R = univ \ (a :: P1 ++ P2) has size 1 or 2
    let U := (a :: (P1 ++ P2)).toFinset
    let R := Finset.univ \ U
    have hUcard : U.card = 1 + P1.length + P2.length := by
      have := List.toFinset_card_of_nodup hnd12
      simp only [List.length_cons, List.length_append] at this
      change U.card = P1.length + P2.length + 1 at this
      omega
    have hRcard : R.card = n - (1 + P1.length + P2.length) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), card_univ, Fintype.card_fin, hUcard]
    have hno_cross : ∀ z ∈ R, ∀ w ∈ P1 ++ P2, ¬ H.Adj z w := by
      intro z hz w hw hzw
      have hzU : z ∉ U := (mem_sdiff.mp hz).2
      rcases List.mem_append.mp hw with hw1 | hw2
      · rcases hcl1 w hw1 z hzw.symm with rfl | hz1
        · exact hzU (by simp [U])
        · exact hzU (by simp [U, hz1])
      · rcases hcl2 w hw2 z hzw.symm with rfl | hz2
        · exact hzU (by simp [U])
        · exact hzU (by simp [U, hz2])
    have hR_ge2 : 2 ≤ R.card := by
      by_contra hlt
      have hR1 : R.card = 1 := by omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hR1
      have hzR : z ∈ R := by rw [hz_eq]; exact mem_singleton_self z
      have hza : z ≠ a := fun h => (mem_sdiff.mp hzR).2 (by simp [U, h])
      have hsub : H.neighborFinset z ⊆ {a} := by
        intro w hw
        have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hw
        by_cases hwU : w ∈ U
        · simp only [U, List.mem_toFinset, List.mem_cons] at hwU
          rcases hwU with rfl | hw12
          · simp
          · exact (hno_cross z hzR w hw12 hzw).elim
        · have hwR : w ∈ R := mem_sdiff.mpr ⟨mem_univ w, hwU⟩
          rw [hz_eq, mem_singleton] at hwR
          exact ((hwR ▸ hzw).ne rfl).elim
      have hle1 : (H.neighborFinset z).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      have := hdeg2 z hza
      change (H.neighborFinset z).card = 2 at this
      omega
    -- Must be n = 7, P1.length = 2, P2.length = 2, R.card = 2
    have hn7' : n = 7 := by omega
    have hP1_2 : P1.length = 2 := by omega
    have hP2_2 : P2.length = 2 := by omega
    have hR2 : R.card = 2 := by omega
    subst hn7'
    obtain ⟨z0, z1, hz01, hR_eq⟩ := Finset.card_eq_two.mp hR2
    have hz0R : z0 ∈ R := by rw [hR_eq]; simp
    have hz1R : z1 ∈ R := by rw [hR_eq]; simp
    have hz0a : z0 ≠ a := fun h => (mem_sdiff.mp hz0R).2 (by simp [U, h])
    have hz1a : z1 ≠ a := fun h => (mem_sdiff.mp hz1R).2 (by simp [U, h])
    have hnb_z : ∀ z ∈ R, H.neighborFinset z ⊆ ({a} ∪ R).erase z := by
      intro z hz w hw
      have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hw
      refine mem_erase.mpr ⟨hzw.ne.symm, ?_⟩
      by_cases hwU : w ∈ U
      · simp only [U, List.mem_toFinset, List.mem_cons] at hwU
        rcases hwU with rfl | hw12
        · simp
        · exact (hno_cross z hz w hw12 hzw).elim
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ w, hwU⟩)
    have hz0_nb : H.neighborFinset z0 = {a, z1} := by
      have hsub : H.neighborFinset z0 ⊆ {a, z1} := by
        intro w hw
        have h := hnb_z z0 hz0R hw
        rw [hR_eq] at h
        simp only [mem_erase, mem_union, mem_singleton, mem_insert] at h
        rcases h with ⟨hneq, rfl | rfl | rfl⟩
        · simp
        · exact (hneq rfl).elim
        · simp
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [card_pair hz1a.symm]; change 2 ≤ H.degree z0; rw [hdeg2 z0 hz0a])
    have hz1_nb : H.neighborFinset z1 = {a, z0} := by
      have hsub : H.neighborFinset z1 ⊆ {a, z0} := by
        intro w hw
        have h := hnb_z z1 hz1R hw
        rw [hR_eq] at h
        simp only [mem_erase, mem_union, mem_singleton, mem_insert] at h
        rcases h with ⟨hneq, rfl | rfl | rfl⟩
        · simp
        · simp
        · exact (hneq rfl).elim
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [card_pair hz0a.symm]; change 2 ≤ H.degree z1; rw [hdeg2 z1 hz1a])
    have haz0 : H.Adj a z0 := ((H.mem_neighborFinset z0 a).mp (hz0_nb ▸ by simp)).symm
    have hz0z1 : H.Adj z0 z1 := (H.mem_neighborFinset z0 z1).mp (hz0_nb ▸ by simp)
    have haz1 : H.Adj a z1 := ((H.mem_neighborFinset z1 a).mp (hz1_nb ▸ by simp)).symm
    rcases P1 with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hP1_2
    rcases P2 with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hP2_2
    have hu0x : u0 = x := by simpa using h01
    have hv0y : v0 = y := by simpa using h02
    have hz0U : z0 ∉ a :: [u0, u1, v0, v1] := fun h => (mem_sdiff.mp hz0R).2 (by simpa [U] using h)
    have hz1U : z1 ∉ a :: [u0, u1, v0, v1] := fun h => (mem_sdiff.mp hz1R).2 (by simpa [U] using h)
    have hnd7 : [a, u0, u1, v0, v1, z0, z1].Nodup := by
      have h1 : ([a, u0, u1, v0, v1] ++ [z0, z1]).Nodup := by
        rw [List.nodup_append]
        refine ⟨by simpa using hnd12, by simp [hz01], fun w hw t ht hwt => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hz0U (hwt ▸ hw)
        · exact hz1U (hwt ▸ hw)
      simpa using h1
    refine case_g7_A1_222 H [a, u0, u1, v0, v1, z0, z1] rfl hnd7 fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu0x]; exact hax
    · simpa using hc1 0 (by omega)
    · simpa using he1.symm
    · rw [hv0y]; exact hay
    · simpa using hc2 0 (by omega)
    · simpa using he2.symm
    · exact haz0
    · exact hz0z1
    · exact haz1.symm

/-! ### Part 9: Case |A| = 2 (two vertices a, b of degree >= 3, rest degree 2) -/

private lemma solve_A2_bridge {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ v, 2 ≤ H.degree v)
    {a b : Fin n} (hab : H.Adj a b) (hda : 3 ≤ H.degree a) (hdb : 3 ≤ H.degree b)
    (hdeg2 : ∀ v, v ≠ a → v ≠ b → H.degree v = 2)
    (hbr : ¬ (H.deleteEdges {s(a, b)}).Connected) :
    (7 : ℝ) / 3 ≤ fdn H := by
  classical
  let H' := H.deleteEdges {s(a, b)}
  obtain ⟨Ca, Cb, haC, hbC, hdisj, hcov, hCa3, hCb3, hdeg', hclA, hclB⟩ :=
    bridge_split H hconn hdeg hab hda hdb hbr
  have hsumC : Ca.card + Cb.card = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hcov, card_univ, Fintype.card_fin] at this
    omega
  have htri : ∀ (u : Fin n) (Cu : Finset (Fin n)), u ∈ Cu → Cu.card = 3 →
      (∀ x ∈ Cu, ∀ y, H'.Adj x y → y ∈ Cu) →
      ∃ x0 x1, u ≠ x0 ∧ u ≠ x1 ∧ x0 ≠ x1 ∧ Cu = {u, x0, x1} ∧
        H.Adj u x0 ∧ H.Adj x0 x1 ∧ H.Adj x1 u := by
    intro u Cu huCu hCu3 hcl
    obtain ⟨x0, x1, hx01, heq⟩ := Finset.card_eq_two.mp (show (Cu.erase u).card = 2 by
      rw [card_erase_of_mem huCu]; omega)
    have hux0 : u ≠ x0 := (mem_erase.mp (heq ▸ by simp : x0 ∈ Cu.erase u)).1.symm
    have hux1 : u ≠ x1 := (mem_erase.mp (heq ▸ by simp : x1 ∈ Cu.erase u)).1.symm
    have hCu_eq : Cu = {u, x0, x1} := by rw [← insert_erase huCu, heq]
    have hall_adj : ∀ z ∈ Cu, ∀ w ∈ Cu, z ≠ w → H.Adj z w := by
      intro z hz w hw hzw
      have hsub : H'.neighborFinset z ⊆ Cu.erase z := fun t ht =>
        mem_erase.mpr ⟨((H'.mem_neighborFinset z t).mp ht).ne.symm,
          hcl z hz t ((H'.mem_neighborFinset z t).mp ht)⟩
      have hnb_eq : H'.neighborFinset z = Cu.erase z :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hz, hCu3]; exact hdeg' z)
      exact (deleteEdges_adj.mp ((H'.mem_neighborFinset z w).mp
        (hnb_eq ▸ mem_erase.mpr ⟨hzw.symm, hw⟩))).1
    refine ⟨x0, x1, hux0, hux1, hx01, hCu_eq,
      hall_adj u huCu x0 (hCu_eq ▸ by simp) hux0,
      hall_adj x0 (hCu_eq ▸ by simp) x1 (hCu_eq ▸ by simp) hx01,
      hall_adj x1 (hCu_eq ▸ by simp) u huCu hux1.symm⟩
  have hc4 : ∀ (u v : Fin n) (Cu : Finset (Fin n)), u ∈ Cu → v ∉ Cu → Cu.card = 4 →
      (∀ x ∈ Cu, x ≠ u → H'.degree x = 2) →
      (∀ x ∈ Cu, ∀ y, H'.Adj x y → y ∈ Cu) →
      ∃ y0 y1 y2, u ≠ y0 ∧ u ≠ y1 ∧ u ≠ y2 ∧ y0 ≠ y1 ∧ y0 ≠ y2 ∧ y1 ≠ y2 ∧
        Cu = {u, y0, y1, y2} ∧ H.Adj u y0 ∧ H.Adj y0 y1 ∧ H.Adj y1 y2 ∧ H.Adj y2 u := by
    intro u v Cu huCu _ hCu4 hd2Cu hcl
    obtain ⟨p, q, r, hpq, hpr, hqr, h3⟩ := card_eq_three_elems (show (Cu.erase u).card = 3 by
      rw [card_erase_of_mem huCu]; omega)
    have hup : u ≠ p := (mem_erase.mp (h3 ▸ by simp : p ∈ Cu.erase u)).1.symm
    have huq : u ≠ q := (mem_erase.mp (h3 ▸ by simp : q ∈ Cu.erase u)).1.symm
    have hur : u ≠ r := (mem_erase.mp (h3 ▸ by simp : r ∈ Cu.erase u)).1.symm
    have hCu_eq : Cu = {u, p, q, r} := by rw [← insert_erase huCu, h3]
    -- u has >= 2 neighbors in {p, q, r}; pick one y0
    have hsub_u : H'.neighborFinset u ⊆ {p, q, r} := by
      intro z hz
      have hzu := ((H'.mem_neighborFinset u z).mp hz).ne.symm
      have hzC := hcl u huCu z ((H'.mem_neighborFinset u z).mp hz)
      have : z ∈ Cu.erase u := mem_erase.mpr ⟨hzu, hzC⟩
      rwa [h3] at this
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (show 0 < (H'.neighborFinset u).card by
      have := hdeg' u; change 2 ≤ (H'.neighborFinset u).card at this; omega)
    have huy0' : H'.Adj u y0 := (H'.mem_neighborFinset u y0).mp hy0
    have hy0_mem : y0 ∈ ({p, q, r} : Finset (Fin n)) := hsub_u hy0
    have hy0_in_Cu : y0 ∈ Cu := hCu_eq ▸ by
      simp only [mem_insert, mem_singleton] at hy0_mem ⊢; tauto
    have hy0_ne_u : y0 ≠ u := huy0'.ne.symm
    obtain ⟨y1, hy1u, hy0y1', hnb_y0⟩ := other_neighbor_of_deg2 H' (hd2Cu y0 hy0_in_Cu hy0_ne_u) huy0'.symm
    have hy1_in_Cu : y1 ∈ Cu := hcl y0 hy0_in_Cu y1 hy0y1'
    have hy1_ne_y0 : y1 ≠ y0 := hy0y1'.ne.symm
    have hrem1 : (((Cu.erase u).erase y0).erase y1).card = 1 := by
      have hy0e : y0 ∈ Cu.erase u := mem_erase.mpr ⟨hy0_ne_u, hy0_in_Cu⟩
      have hy1e : y1 ∈ (Cu.erase u).erase y0 := mem_erase.mpr ⟨hy1_ne_y0, mem_erase.mpr ⟨hy1u, hy1_in_Cu⟩⟩
      rw [card_erase_of_mem hy1e, card_erase_of_mem hy0e, card_erase_of_mem huCu, hCu4]
    obtain ⟨y2, hy2_eq⟩ := Finset.card_eq_one.mp hrem1
    have hy2m : y2 ∈ ((Cu.erase u).erase y0).erase y1 := by rw [hy2_eq]; simp
    have hy2_ne_y1 : y2 ≠ y1 := (mem_erase.mp hy2m).1
    have hy2_ne_y0 : y2 ≠ y0 := (mem_erase.mp (mem_erase.mp hy2m).2).1
    have hy2_ne_u : y2 ≠ u := (mem_erase.mp (mem_erase.mp (mem_erase.mp hy2m).2).2).1
    have hy2_in_Cu : y2 ∈ Cu := (mem_erase.mp (mem_erase.mp (mem_erase.mp hy2m).2).2).2
    have hCu_y : Cu = {u, y0, y1, y2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hy0_ne_u.symm, hy1u.symm, hy2_ne_u.symm]),
            card_insert_of_notMem (by simp [hy1_ne_y0.symm, hy2_ne_y0.symm]),
            card_pair hy2_ne_y1.symm, hCu4]
    have hnb_y2_sub : H'.neighborFinset y2 ⊆ {u, y1} := by
      intro z hz
      have hzy2 : H'.Adj y2 z := (H'.mem_neighborFinset y2 z).mp hz
      have hzC : z ∈ Cu := hcl y2 hy2_in_Cu z hzy2
      rw [hCu_y] at hzC
      simp only [mem_insert, mem_singleton] at hzC
      rcases hzC with hzC | hzC | hzC | hzC
      · subst z; simp
      · subst z
        rcases hnb_y0 y2 hzy2.symm with h | h
        · exact (hy2_ne_u h).elim
        · exact (hy2_ne_y1 h).elim
      · subst z; simp
      · subst z; exact (hzy2.ne rfl).elim
    have hnb_y2_eq : H'.neighborFinset y2 = {u, y1} :=
      Finset.eq_of_subset_of_card_le hnb_y2_sub (by
        rw [card_pair hy1u.symm]; change 2 ≤ H'.degree y2; rw [hd2Cu y2 hy2_in_Cu hy2_ne_u])
    have hy2u' : H'.Adj y2 u := (H'.mem_neighborFinset y2 u).mp (hnb_y2_eq ▸ by simp)
    have hy2y1' : H'.Adj y2 y1 := (H'.mem_neighborFinset y2 y1).mp (hnb_y2_eq ▸ by simp)
    exact ⟨y0, y1, y2, hy0_ne_u.symm, hy1u.symm, hy2_ne_u.symm, hy1_ne_y0.symm,
      hy2_ne_y0.symm, hy2_ne_y1.symm, hCu_y,
      (deleteEdges_adj.mp huy0').1, (deleteEdges_adj.mp hy0y1').1,
      (deleteEdges_adj.mp hy2y1'.symm).1, (deleteEdges_adj.mp hy2u').1⟩
  have hdd := deleteEdge_degree_eq H hab
  by_cases hn6 : n = 6
  · subst hn6
    have hCa_eq : Ca.card = 3 := by omega
    have hCb_eq : Cb.card = 3 := by omega
    obtain ⟨x0, x1, hax0, hax1, hx01, hCa_e, ha0, h01, h1a⟩ := htri a Ca haC hCa_eq hclA
    obtain ⟨y0, y1, hby0, hby1, hy01, hCb_e, hb0, hy01e, h1b⟩ := htri b Cb hbC hCb_eq hclB
    have hdisj_el : ∀ u ∈ Ca, ∀ v ∈ Cb, u ≠ v := fun u hu v hv h =>
      Finset.disjoint_left.mp hdisj hu (h ▸ hv)
    have hnd6 : [a, b, x0, x1, y0, y1].Nodup := by
      have ha_Cb : ∀ v ∈ ({b, y0, y1} : Finset (Fin 6)), a ≠ v := fun v hv => hdisj_el a haC v (hCb_e ▸ hv)
      have hx0_Cb : ∀ v ∈ ({b, y0, y1} : Finset (Fin 6)), x0 ≠ v := fun v hv => hdisj_el x0 (hCa_e ▸ by simp) v (hCb_e ▸ hv)
      have hx1_Cb : ∀ v ∈ ({b, y0, y1} : Finset (Fin 6)), x1 ≠ v := fun v hv => hdisj_el x1 (hCa_e ▸ by simp) v (hCb_e ▸ hv)
      simp [hax0, hax1, hx01, hby0, hby1, hy01,
        ha_Cb b (by simp), ha_Cb y0 (by simp), ha_Cb y1 (by simp),
        (hx0_Cb b (by simp)).symm, hx0_Cb y0 (by simp), hx0_Cb y1 (by simp),
        (hx1_Cb b (by simp)).symm, hx1_Cb y0 (by simp), hx1_Cb y1 (by simp)]
    refine case_g6_A2_br22 H [a, b, x0, x1, y0, y1] rfl hnd6 fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hab
    · exact ha0
    · exact h01
    · exact h1a
    · exact hb0
    · exact hy01e
    · exact h1b
  · have hn7' : n = 7 := by omega
    subst hn7'
    have hbr23 : ∀ (u v : Fin 7) (Cu Cv : Finset (Fin 7)),
        H.Adj u v → u ∈ Cu → v ∈ Cv → Disjoint Cu Cv →
        Cu.card = 3 → Cv.card = 4 →
        (∀ x ∈ Cu, ∀ y, H'.Adj x y → y ∈ Cu) →
        (∀ x ∈ Cv, ∀ y, H'.Adj x y → y ∈ Cv) →
        (∀ x ∈ Cv, x ≠ v → H'.degree x = 2) →
        (7 : ℝ) / 3 ≤ fdn H := by
      intro u v Cu Cv huv huC hvC hdj h3 h4 hclU hclV hd2V
      obtain ⟨x0, x1, hux0, hux1, hx01, hCu_e, hu0, h01, h1u⟩ := htri u Cu huC h3 hclU
      have hu_nCv : u ∉ Cv := Finset.disjoint_left.mp hdj huC
      obtain ⟨y0, y1, y2, hvy0, hvy1, hvy2, hy01, hy02, hy12, hCv_e, hv0, h12, h23, h3v⟩ :=
        hc4 v u Cv hvC hu_nCv h4 hd2V hclV
      have hdisj_el : ∀ p ∈ Cu, ∀ q ∈ Cv, p ≠ q := fun p hp q hq h =>
        Finset.disjoint_left.mp hdj hp (h ▸ hq)
      have hnd7 : [u, v, x0, x1, y0, y1, y2].Nodup := by
        have hu_Cv : ∀ q ∈ ({v, y0, y1, y2} : Finset (Fin 7)), u ≠ q := fun q hq => hdisj_el u huC q (hCv_e ▸ hq)
        have hx0_Cv : ∀ q ∈ ({v, y0, y1, y2} : Finset (Fin 7)), x0 ≠ q := fun q hq => hdisj_el x0 (hCu_e ▸ by simp) q (hCv_e ▸ hq)
        have hx1_Cv : ∀ q ∈ ({v, y0, y1, y2} : Finset (Fin 7)), x1 ≠ q := fun q hq => hdisj_el x1 (hCu_e ▸ by simp) q (hCv_e ▸ hq)
        simp [hux0, hux1, hx01, hvy0, hvy1, hvy2, hy01, hy02, hy12,
          hu_Cv v (by simp), hu_Cv y0 (by simp), hu_Cv y1 (by simp), hu_Cv y2 (by simp),
          (hx0_Cv v (by simp)).symm, hx0_Cv y0 (by simp), hx0_Cv y1 (by simp), hx0_Cv y2 (by simp),
          (hx1_Cv v (by simp)).symm, hx1_Cv y0 (by simp), hx1_Cv y1 (by simp), hx1_Cv y2 (by simp)]
      refine case_g7_A2_br23 H [u, v, x0, x1, y0, y1, y2] rfl hnd7 fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact huv
      · exact hu0
      · exact h01
      · exact h1u
      · exact hv0
      · exact h12
      · exact h23
      · exact h3v
    by_cases hCa3_eq : Ca.card = 3
    · exact hbr23 a b Ca Cb hab haC hbC hdisj hCa3_eq (by omega) hclA hclB fun x hx hxb => by
        have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj haC (h ▸ hx)
        rw [show H'.degree x = H.degree x from hdd.1 x hxa hxb]; exact hdeg2 x hxa hxb
    · exact hbr23 b a Cb Ca hab.symm hbC haC hdisj.symm (by omega) (by omega) hclB hclA fun x hx hxa => by
        have hxb : x ≠ b := fun h => Finset.disjoint_left.mp hdisj (h ▸ hx) hbC
        rw [show H'.degree x = H.degree x from hdd.1 x hxa hxb]; exact hdeg2 x hxa hxb

private lemma solve_A2_nonadj_m4 (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj]
    {a b : Fin 7} (hab_ne : a ≠ b) (hda : 3 ≤ H.degree a) (hdb : 3 ≤ H.degree b)
    (hdeg2 : ∀ v, v ≠ a → v ≠ b → H.degree v = 2)
    (Sab B' : Finset (Fin 7))
    (hNa_sub : H.neighborFinset a ⊆ Sab ∪ B') (hNb_sub : H.neighborFinset b ⊆ Sab ∪ B')
    (hSab_adj : ∀ s ∈ Sab, H.Adj a s ∧ H.Adj b s)
    (hB'_nb : ∀ u ∈ B', ∀ z, H.Adj u z → z = a ∨ z = b ∨ z ∈ B')
    (hB'_notBoth : ∀ u ∈ B', ¬ (H.Adj a u ∧ H.Adj b u))
    (hdisj_SB : ∀ s ∈ Sab, ∀ u ∈ B', s ≠ u)
    (hB'_ne_ab : ∀ u ∈ B', u ≠ a ∧ u ≠ b)
    (hSab_ne_ab : ∀ s ∈ Sab, s ≠ a ∧ s ≠ b)
    (hm4 : B'.card = 4) (hk1 : Sab.card = 1) :
    (7 : ℝ) / 3 ≤ fdn H := by
  classical
  obtain ⟨s0, hSe⟩ := Finset.card_eq_one.mp hk1
  have hs0 := hSab_ne_ab s0 (hSe ▸ by simp)
  let Na' := H.neighborFinset a ∩ B'
  let Nb' := H.neighborFinset b ∩ B'
  have hdjAB : Disjoint Na' Nb' := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    exact hB'_notBoth z (mem_inter.mp hza).2
      ⟨(H.mem_neighborFinset a z).mp (mem_inter.mp hza).1,
       (H.mem_neighborFinset b z).mp (mem_inter.mp hzb).1⟩
  have hNa'_ge2 : 2 ≤ Na'.card := by
    have hsub : H.neighborFinset a ⊆ Sab ∪ Na' := by
      intro z hz
      rcases mem_union.mp (hNa_sub hz) with hzS | hzB'
      · exact mem_union_left _ hzS
      · exact mem_union_right _ (mem_inter.mpr ⟨hz, hzB'⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change 3 ≤ (H.neighborFinset a).card at hda; omega
  have hNb'_ge2 : 2 ≤ Nb'.card := by
    have hsub : H.neighborFinset b ⊆ Sab ∪ Nb' := by
      intro z hz
      rcases mem_union.mp (hNb_sub hz) with hzS | hzB'
      · exact mem_union_left _ hzS
      · exact mem_union_right _ (mem_inter.mpr ⟨hz, hzB'⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change 3 ≤ (H.neighborFinset b).card at hdb; omega
  have hU_sub : Na' ∪ Nb' ⊆ B' := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hU_card : Na'.card + Nb'.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdjAB]
    exact (Finset.card_le_card hU_sub).trans hm4.le
  have hNa'_eq2 : Na'.card = 2 := by omega
  have hNb'_eq2 : Nb'.card = 2 := by omega
  have hB'_eqU : Na' ∪ Nb' = B' := Finset.eq_of_subset_of_card_le hU_sub (by
    rw [Finset.card_union_of_disjoint hdjAB, hNa'_eq2, hNb'_eq2, hm4])
  obtain ⟨u1, u2, hu12, hNa_e⟩ := Finset.card_eq_two.mp hNa'_eq2
  obtain ⟨v1, v2, hv12, hNb_e⟩ := Finset.card_eq_two.mp hNb'_eq2
  have hu1A : u1 ∈ Na' := hNa_e ▸ by simp
  have hu2A : u2 ∈ Na' := hNa_e ▸ by simp
  have hv1B : v1 ∈ Nb' := hNb_e ▸ by simp
  have hv2B : v2 ∈ Nb' := hNb_e ▸ by simp
  have hu1B' : u1 ∈ B' := (mem_inter.mp hu1A).2
  have hu2B' : u2 ∈ B' := (mem_inter.mp hu2A).2
  have hv1B' : v1 ∈ B' := (mem_inter.mp hv1B).2
  have hv2B' : v2 ∈ B' := (mem_inter.mp hv2B).2
  have hau1 : H.Adj a u1 := (H.mem_neighborFinset a u1).mp (mem_inter.mp hu1A).1
  have hau2 : H.Adj a u2 := (H.mem_neighborFinset a u2).mp (mem_inter.mp hu2A).1
  have hbv1 : H.Adj b v1 := (H.mem_neighborFinset b v1).mp (mem_inter.mp hv1B).1
  have hbv2 : H.Adj b v2 := (H.mem_neighborFinset b v2).mp (mem_inter.mp hv2B).1
  have hu1v1 : u1 ≠ v1 := fun h => Finset.disjoint_left.mp hdjAB hu1A (h ▸ hv1B)
  have hu1v2 : u1 ≠ v2 := fun h => Finset.disjoint_left.mp hdjAB hu1A (h ▸ hv2B)
  have hu2v1 : u2 ≠ v1 := fun h => Finset.disjoint_left.mp hdjAB hu2A (h ▸ hv1B)
  have hu2v2 : u2 ≠ v2 := fun h => Finset.disjoint_left.mp hdjAB hu2A (h ▸ hv2B)
  have hu1ab := hB'_ne_ab u1 hu1B'; have hu2ab := hB'_ne_ab u2 hu2B'
  have hv1ab := hB'_ne_ab v1 hv1B'; have hv2ab := hB'_ne_ab v2 hv2B'
  have hB'_4 : B' = {u1, u2, v1, v2} := by
    rw [← hB'_eqU, hNa_e, hNb_e]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  obtain ⟨z, hza, hu1z, hnb_u1⟩ := other_neighbor_of_deg2 H (hdeg2 u1 hu1ab.1 hu1ab.2) hau1.symm
  have hzB' : z ∈ B' := by
    rcases hB'_nb u1 hu1B' z hu1z with rfl | rfl | hz'
    · exact (hza rfl).elim
    · exact (hB'_notBoth u1 hu1B' ⟨hau1, hu1z.symm⟩).elim
    · exact hz'
  rw [hB'_4] at hzB'; simp only [mem_insert, mem_singleton] at hzB'
  have hgo_abab : ∀ (p1 p2 : Fin 7), p1 ∈ Nb' → p2 ∈ Nb' → p1 ≠ p2 →
      H.Adj b p1 → H.Adj b p2 → H.Adj u1 p1 → H.Adj u2 p2 → (7 : ℝ) / 3 ≤ fdn H := by
    intro p1 p2 hp1 hp2 hp12 hbp1 hbp2 h1 h2
    have hp1B' : p1 ∈ B' := (mem_inter.mp hp1).2
    have hp2B' : p2 ∈ B' := (mem_inter.mp hp2).2
    have hp1ab := hB'_ne_ab p1 hp1B'; have hp2ab := hB'_ne_ab p2 hp2B'
    have hu1p1 : u1 ≠ p1 := fun h => Finset.disjoint_left.mp hdjAB hu1A (h ▸ hp1)
    have hu1p2 : u1 ≠ p2 := fun h => Finset.disjoint_left.mp hdjAB hu1A (h ▸ hp2)
    have hu2p1 : u2 ≠ p1 := fun h => Finset.disjoint_left.mp hdjAB hu2A (h ▸ hp1)
    have hu2p2 : u2 ≠ p2 := fun h => Finset.disjoint_left.mp hdjAB hu2A (h ▸ hp2)
    have hnd7 : [a, b, s0, u1, p1, u2, p2].Nodup := by
      simp [hab_ne, hs0.1.symm, hu1ab.1.symm, hp1ab.1.symm, hu2ab.1.symm, hp2ab.1.symm,
        hs0.2.symm, hu1ab.2.symm, hp1ab.2.symm, hu2ab.2.symm, hp2ab.2.symm,
        hu12, hp12, hu1p1, hu1p2, hu2p1.symm, hu2p2,
        hdisj_SB s0 (hSe ▸ by simp) u1 hu1B', hdisj_SB s0 (hSe ▸ by simp) p1 hp1B',
        hdisj_SB s0 (hSe ▸ by simp) u2 hu2B', hdisj_SB s0 (hSe ▸ by simp) p2 hp2B']
    refine case_g7_A2_1abab H [a, b, s0, u1, p1, u2, p2] rfl hnd7 fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hSab_adj s0 (hSe ▸ by simp)).1
    · exact (hSab_adj s0 (hSe ▸ by simp)).2
    · exact hau1
    · exact h1
    · exact hbp1.symm
    · exact hau2
    · exact h2
    · exact hbp2.symm
  rcases hzB' with hzB' | hzB' | hzB' | hzB'
  · subst z; exact (hu1z.ne rfl).elim
  · subst z
    obtain ⟨w, hwb, hv1w, _⟩ := other_neighbor_of_deg2 H (hdeg2 v1 hv1ab.1 hv1ab.2) hbv1.symm
    have hwB' : w ∈ B' := by
      rcases hB'_nb v1 hv1B' w hv1w with rfl | rfl | hw'
      · exact (hB'_notBoth v1 hv1B' ⟨hv1w.symm, hbv1⟩).elim
      · exact (hwb rfl).elim
      · exact hw'
    have hv1v2 : H.Adj v1 v2 := by
      rw [hB'_4] at hwB'; simp only [mem_insert, mem_singleton] at hwB'
      rcases hwB' with hwB' | hwB' | hwB' | hwB'
      · subst w
        rcases hnb_u1 v1 hv1w.symm with h | h
        · exact (hv1ab.1 h).elim
        · exact (hu2v1.symm h).elim
      · subst w
        rcases degree2_neighbors_eq H (hdeg2 u2 hu2ab.1 hu2ab.2) hau2.symm hu1z.symm hu1ab.1.symm v1 hv1w.symm with h | h
        · exact (hv1ab.1 h).elim
        · exact (hu1v1.symm h).elim
      · subst w; exact (hv1w.ne rfl).elim
      · subst w; exact hv1w
    have hnd7 : [a, b, s0, u1, u2, v1, v2].Nodup := by
      simp [hab_ne, hs0.1.symm, hu1ab.1.symm, hu2ab.1.symm, hv1ab.1.symm, hv2ab.1.symm,
        hs0.2.symm, hu1ab.2.symm, hu2ab.2.symm, hv1ab.2.symm, hv2ab.2.symm,
        hu12, hv12, hu1v1, hu1v2, hu2v1, hu2v2,
        hdisj_SB s0 (hSe ▸ by simp) u1 hu1B', hdisj_SB s0 (hSe ▸ by simp) u2 hu2B',
        hdisj_SB s0 (hSe ▸ by simp) v1 hv1B', hdisj_SB s0 (hSe ▸ by simp) v2 hv2B']
    refine case_g7_A2_1aabb H [a, b, s0, u1, u2, v1, v2] rfl hnd7 fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hSab_adj s0 (hSe ▸ by simp)).1
    · exact (hSab_adj s0 (hSe ▸ by simp)).2
    · exact hau1
    · exact hu1z
    · exact hau2.symm
    · exact hbv1
    · exact hv1v2
    · exact hbv2.symm
  · subst z
    obtain ⟨w, hwa, hu2w, _⟩ := other_neighbor_of_deg2 H (hdeg2 u2 hu2ab.1 hu2ab.2) hau2.symm
    have hwB' : w ∈ B' := by
      rcases hB'_nb u2 hu2B' w hu2w with rfl | rfl | hw'
      · exact (hwa rfl).elim
      · exact (hB'_notBoth u2 hu2B' ⟨hau2, hu2w.symm⟩).elim
      · exact hw'
    have hu2v2_a : H.Adj u2 v2 := by
      rw [hB'_4] at hwB'; simp only [mem_insert, mem_singleton] at hwB'
      rcases hwB' with hwB' | hwB' | hwB' | hwB'
      · subst w
        rcases hnb_u1 u2 hu2w.symm with h | h
        · exact (hu2ab.1 h).elim
        · exact (hu2v1 h).elim
      · subst w; exact (hu2w.ne rfl).elim
      · subst w
        rcases degree2_neighbors_eq H (hdeg2 v1 hv1ab.1 hv1ab.2) hbv1.symm hu1z.symm hu1ab.2.symm u2 hu2w.symm with h | h
        · exact (hu2ab.2 h).elim
        · exact (hu12.symm h).elim
      · subst w; exact hu2w
    exact hgo_abab v1 v2 hv1B hv2B hv12 hbv1 hbv2 hu1z hu2v2_a
  · subst z
    obtain ⟨w, hwa, hu2w, _⟩ := other_neighbor_of_deg2 H (hdeg2 u2 hu2ab.1 hu2ab.2) hau2.symm
    have hwB' : w ∈ B' := by
      rcases hB'_nb u2 hu2B' w hu2w with rfl | rfl | hw'
      · exact (hwa rfl).elim
      · exact (hB'_notBoth u2 hu2B' ⟨hau2, hu2w.symm⟩).elim
      · exact hw'
    have hu2v1_a : H.Adj u2 v1 := by
      rw [hB'_4] at hwB'; simp only [mem_insert, mem_singleton] at hwB'
      rcases hwB' with hwB' | hwB' | hwB' | hwB'
      · subst w
        rcases hnb_u1 u2 hu2w.symm with h | h
        · exact (hu2ab.1 h).elim
        · exact (hu2v2 h).elim
      · subst w; exact (hu2w.ne rfl).elim
      · subst w; exact hu2w
      · subst w
        rcases degree2_neighbors_eq H (hdeg2 v2 hv2ab.1 hv2ab.2) hbv2.symm hu1z.symm hu1ab.2.symm u2 hu2w.symm with h | h
        · exact (hu2ab.2 h).elim
        · exact (hu12.symm h).elim
    exact hgo_abab v2 v1 hv2B hv1B hv12.symm hbv2 hbv1 hu1z hu2v1_a

private lemma solve_A2_nonadj {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {a b : Fin n} (hab_ne : a ≠ b) (hnab : ¬ H.Adj a b)
    (hda : 3 ≤ H.degree a) (hdb : 3 ≤ H.degree b)
    (hdeg2 : ∀ v, v ≠ a → v ≠ b → H.degree v = 2) :
    (7 : ℝ) / 3 ≤ fdn H := by
  classical
  let B := (Finset.univ.erase a).erase b
  have hBcard : B.card = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have hNa_sub : H.neighborFinset a ⊆ B := by
    intro v hv
    have hav := (H.mem_neighborFinset a v).mp hv
    exact mem_erase.mpr ⟨fun h => hnab (h ▸ hav), mem_erase.mpr ⟨hav.ne.symm, mem_univ v⟩⟩
  have hNb_sub : H.neighborFinset b ⊆ B := by
    intro v hv
    have hbv := (H.mem_neighborFinset b v).mp hv
    exact mem_erase.mpr ⟨hbv.ne.symm, mem_erase.mpr ⟨fun h => hnab (h ▸ hbv).symm, mem_univ v⟩⟩
  let Sab := H.neighborFinset a ∩ H.neighborFinset b
  let B' := B \ Sab
  have hSab_sub : Sab ⊆ B := Finset.inter_subset_left.trans hNa_sub
  have hkm : Sab.card + B'.card = n - 2 := by
    have := Finset.card_sdiff_add_card_inter B Sab
    rw [Finset.inter_eq_right.mpr hSab_sub, hBcard] at this
    change B'.card + Sab.card = n - 2 at this
    omega
  have hk_low : 6 ≤ (n - 2) + Sab.card := by
    have hu := Finset.card_union_add_card_inter (H.neighborFinset a) (H.neighborFinset b)
    change (H.neighborFinset a ∪ H.neighborFinset b).card + Sab.card =
      (H.neighborFinset a).card + (H.neighborFinset b).card at hu
    have hle : (H.neighborFinset a ∪ H.neighborFinset b).card ≤ B.card :=
      Finset.card_le_card (Finset.union_subset hNa_sub hNb_sub)
    change 3 ≤ (H.neighborFinset a).card at hda
    change 3 ≤ (H.neighborFinset b).card at hdb
    omega
  have hSab_adj : ∀ s ∈ Sab, H.Adj a s ∧ H.Adj b s := fun s hs =>
    ⟨(H.mem_neighborFinset a s).mp (mem_inter.mp hs).1,
     (H.mem_neighborFinset b s).mp (mem_inter.mp hs).2⟩
  have hSab_only : ∀ s ∈ Sab, ∀ z, H.Adj s z → z = a ∨ z = b := by
    intro s hs z hsz
    have hsB : s ∈ B := hSab_sub hs
    have hsa : s ≠ a := (mem_erase.mp (mem_erase.mp hsB).2).1
    have hsb : s ≠ b := (mem_erase.mp hsB).1
    exact degree2_neighbors_eq H (hdeg2 s hsa hsb) (hSab_adj s hs).1.symm (hSab_adj s hs).2.symm hab_ne z hsz
  have hB'_nb : ∀ u ∈ B', ∀ z, H.Adj u z → z = a ∨ z = b ∨ z ∈ B' := by
    intro u hu z huz
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · right; right
        have hzB : z ∈ B := mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, mem_univ z⟩⟩
        refine mem_sdiff.mpr ⟨hzB, fun hzS => ?_⟩
        rcases hSab_only z hzS u huz.symm with rfl | rfl
        · exact (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hu).1).2).1 rfl
        · exact (mem_erase.mp (mem_sdiff.mp hu).1).1 rfl
  have hB'_notBoth : ∀ u ∈ B', ¬ (H.Adj a u ∧ H.Adj b u) := fun u hu ⟨ha, hb⟩ =>
    (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(H.mem_neighborFinset a u).mpr ha, (H.mem_neighborFinset b u).mpr hb⟩)
  have hm_ne1 : B'.card ≠ 1 := by
    intro hm1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hm1
    have huB' : u ∈ B' := hu_eq ▸ mem_singleton_self u
    have hua : u ≠ a := (mem_erase.mp (mem_erase.mp (mem_sdiff.mp huB').1).2).1
    have hub : u ≠ b := (mem_erase.mp (mem_sdiff.mp huB').1).1
    have hsub : H.neighborFinset u ⊆ {a, b} := by
      intro z hz
      have huz := (H.mem_neighborFinset u z).mp hz
      rcases hB'_nb u huB' z huz with rfl | rfl | hz'
      · simp
      · simp
      · rw [hu_eq, mem_singleton] at hz'; exact ((hz' ▸ huz).ne rfl).elim
    have heq : H.neighborFinset u = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hab_ne]; change 2 ≤ H.degree u; rw [hdeg2 u hua hub])
    exact hB'_notBoth u huB'
      ⟨((H.mem_neighborFinset u a).mp (heq ▸ by simp)).symm,
       ((H.mem_neighborFinset u b).mp (heq ▸ by simp)).symm⟩
  -- Helper for K_{2, n-2} when B' = empty
  by_cases hm0 : B'.card = 0
  · have hk_eq : Sab.card = n - 2 := by omega
    interval_cases n
    · obtain ⟨s0, s1, s2, h01, h02, h12, hSe⟩ := card_eq_three_elems hk_eq
      have hne : ∀ s ∈ Sab, s ≠ a ∧ s ≠ b := fun s hs =>
        ⟨(mem_erase.mp (mem_erase.mp (hSab_sub hs)).2).1, (mem_erase.mp (hSab_sub hs)).1⟩
      have h0 := hne s0 (hSe ▸ by simp); have h1 := hne s1 (hSe ▸ by simp); have h2 := hne s2 (hSe ▸ by simp)
      refine case_g5_A2_K23 H [a, b, s0, s1, s2] rfl
        (by simp [hab_ne, h0.1.symm, h1.1.symm, h2.1.symm, h0.2.symm, h1.2.symm, h2.2.symm, h01, h02, h12]) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hSab_adj s0 (hSe ▸ by simp)).1
      · exact (hSab_adj s0 (hSe ▸ by simp)).2
      · exact (hSab_adj s1 (hSe ▸ by simp)).1
      · exact (hSab_adj s1 (hSe ▸ by simp)).2
      · exact (hSab_adj s2 (hSe ▸ by simp)).1
      · exact (hSab_adj s2 (hSe ▸ by simp)).2
    · obtain ⟨s0, s1, s2, s3, h01, h02, h03, h12, h13, h23, hSe⟩ := card_eq_four_elems hk_eq
      have hne : ∀ s ∈ Sab, s ≠ a ∧ s ≠ b := fun s hs =>
        ⟨(mem_erase.mp (mem_erase.mp (hSab_sub hs)).2).1, (mem_erase.mp (hSab_sub hs)).1⟩
      have h0 := hne s0 (hSe ▸ by simp); have h1 := hne s1 (hSe ▸ by simp)
      have h2 := hne s2 (hSe ▸ by simp); have h3 := hne s3 (hSe ▸ by simp)
      refine case_g6_A2_K24 H [a, b, s0, s1, s2, s3] rfl
        (by simp [hab_ne, h0.1.symm, h1.1.symm, h2.1.symm, h3.1.symm,
          h0.2.symm, h1.2.symm, h2.2.symm, h3.2.symm, h01, h02, h03, h12, h13, h23]) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hSab_adj s0 (hSe ▸ by simp)).1
      · exact (hSab_adj s0 (hSe ▸ by simp)).2
      · exact (hSab_adj s1 (hSe ▸ by simp)).1
      · exact (hSab_adj s1 (hSe ▸ by simp)).2
      · exact (hSab_adj s2 (hSe ▸ by simp)).1
      · exact (hSab_adj s2 (hSe ▸ by simp)).2
      · exact (hSab_adj s3 (hSe ▸ by simp)).1
      · exact (hSab_adj s3 (hSe ▸ by simp)).2
    · obtain ⟨s0, s1, s2, s3, s4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hSe⟩ :=
        card_eq_five_elems hk_eq
      have hne : ∀ s ∈ Sab, s ≠ a ∧ s ≠ b := fun s hs =>
        ⟨(mem_erase.mp (mem_erase.mp (hSab_sub hs)).2).1, (mem_erase.mp (hSab_sub hs)).1⟩
      have h0 := hne s0 (hSe ▸ by simp); have h1 := hne s1 (hSe ▸ by simp)
      have h2 := hne s2 (hSe ▸ by simp); have h3 := hne s3 (hSe ▸ by simp)
      have h4 := hne s4 (hSe ▸ by simp)
      refine case_g7_A2_K25 H [a, b, s0, s1, s2, s3, s4] rfl
        (by simp [hab_ne, h0.1.symm, h1.1.symm, h2.1.symm, h3.1.symm, h4.1.symm,
          h0.2.symm, h1.2.symm, h2.2.symm, h3.2.symm, h4.2.symm,
          h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]) fun e he => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hSab_adj s0 (hSe ▸ by simp)).1
      · exact (hSab_adj s0 (hSe ▸ by simp)).2
      · exact (hSab_adj s1 (hSe ▸ by simp)).1
      · exact (hSab_adj s1 (hSe ▸ by simp)).2
      · exact (hSab_adj s2 (hSe ▸ by simp)).1
      · exact (hSab_adj s2 (hSe ▸ by simp)).2
      · exact (hSab_adj s3 (hSe ▸ by simp)).1
      · exact (hSab_adj s3 (hSe ▸ by simp)).2
      · exact (hSab_adj s4 (hSe ▸ by simp)).1
      · exact (hSab_adj s4 (hSe ▸ by simp)).2
  · -- B'.card >= 2, so n = 6 or n = 7
    have hm_ge2 : 2 ≤ B'.card := by omega
    have hdisj_SB : ∀ s ∈ Sab, ∀ u ∈ B', s ≠ u := fun s hs u hu h =>
      (mem_sdiff.mp hu).2 (h ▸ hs)
    have hB'_ne_ab : ∀ u ∈ B', u ≠ a ∧ u ≠ b := fun u hu =>
      ⟨(mem_erase.mp (mem_erase.mp (mem_sdiff.mp hu).1).2).1, (mem_erase.mp (mem_sdiff.mp hu).1).1⟩
    have hSab_ne_ab : ∀ s ∈ Sab, s ≠ a ∧ s ≠ b := fun s hs =>
      ⟨(mem_erase.mp (mem_erase.mp (hSab_sub hs)).2).1, (mem_erase.mp (hSab_sub hs)).1⟩
    by_cases hm2 : B'.card = 2
    · obtain ⟨u, v, huv_ne, hB'e⟩ := Finset.card_eq_two.mp hm2
      have huB' : u ∈ B' := hB'e ▸ by simp
      have hvB' : v ∈ B' := hB'e ▸ by simp
      have huab := hB'_ne_ab u huB'; have hvab := hB'_ne_ab v hvB'
      have hu_sub : H.neighborFinset u ⊆ {a, b, v} := by
        intro z hz
        rcases hB'_nb u huB' z ((H.mem_neighborFinset u z).mp hz) with rfl | rfl | hz'
        · simp
        · simp
        · rw [hB'e] at hz'; simp only [mem_insert, mem_singleton] at hz'
          rcases hz' with hz' | hz'
          · subst z; exact (((H.mem_neighborFinset u u).mp hz).ne rfl).elim
          · subst z; simp
      have hv_sub : H.neighborFinset v ⊆ {a, b, u} := by
        intro z hz
        rcases hB'_nb v hvB' z ((H.mem_neighborFinset v z).mp hz) with rfl | rfl | hz'
        · simp
        · simp
        · rw [hB'e] at hz'; simp only [mem_insert, mem_singleton] at hz'
          rcases hz' with hz' | hz'
          · subst z; simp
          · subst z; exact (((H.mem_neighborFinset v v).mp hz).ne rfl).elim
      have huv_adj : H.Adj u v := by
        by_contra hnuv
        have hsub2 : H.neighborFinset u ⊆ {a, b} := by
          intro z hz; have := hu_sub hz
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · subst z; simp
          · subst z; simp
          · subst z; exact (hnuv ((H.mem_neighborFinset u v).mp hz)).elim
        have heq : H.neighborFinset u = {a, b} :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [card_pair hab_ne]; change 2 ≤ H.degree u; rw [hdeg2 u huab.1 huab.2])
        exact hB'_notBoth u huB'
          ⟨((H.mem_neighborFinset u a).mp (heq ▸ by simp)).symm,
           ((H.mem_neighborFinset u b).mp (heq ▸ by simp)).symm⟩
      have hu_ab : H.Adj a u ∨ H.Adj b u := by
        obtain ⟨z, hzv, huz, _⟩ := other_neighbor_of_deg2 H (hdeg2 u huab.1 huab.2) huv_adj
        have := hu_sub ((H.mem_neighborFinset u z).mpr huz)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · subst z; exact Or.inl huz.symm
        · subst z; exact Or.inr huz.symm
        · exact (hzv h).elim
      have hv_ab : H.Adj a v ∨ H.Adj b v := by
        obtain ⟨z, hzu, hvz, _⟩ := other_neighbor_of_deg2 H (hdeg2 v hvab.1 hvab.2) huv_adj.symm
        have := hv_sub ((H.mem_neighborFinset v z).mpr hvz)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · subst z; exact Or.inl hvz.symm
        · subst z; exact Or.inr hvz.symm
        · exact (hzu h).elim
      by_cases hn6 : n = 6
      · subst hn6
        have hk2 : Sab.card = 2 := by omega
        obtain ⟨s0, s1, hs01, hSe⟩ := Finset.card_eq_two.mp hk2
        have hs0 := hSab_ne_ab s0 (hSe ▸ by simp); have hs1 := hSab_ne_ab s1 (hSe ▸ by simp)
        -- Both a and b must have a neighbor in {u, v} since deg >= 3 and Sab.card = 2
        have ha_uv : H.Adj a u ∨ H.Adj a v := by
          by_contra hno; push Not at hno
          have hsub : H.neighborFinset a ⊆ Sab := by
            intro z hz
            have hzB := hNa_sub hz
            by_contra hzS
            have hzB' : z ∈ B' := mem_sdiff.mpr ⟨hzB, hzS⟩
            rw [hB'e] at hzB'; simp only [mem_insert, mem_singleton] at hzB'
            rcases hzB' with hzB' | hzB'
            · subst z; exact hno.1 ((H.mem_neighborFinset a u).mp hz)
            · subst z; exact hno.2 ((H.mem_neighborFinset a v).mp hz)
          have := Finset.card_le_card hsub
          change 3 ≤ (H.neighborFinset a).card at hda; omega
        have hb_uv : H.Adj b u ∨ H.Adj b v := by
          by_contra hno; push Not at hno
          have hsub : H.neighborFinset b ⊆ Sab := by
            intro z hz
            have hzB := hNb_sub hz
            by_contra hzS
            have hzB' : z ∈ B' := mem_sdiff.mpr ⟨hzB, hzS⟩
            rw [hB'e] at hzB'; simp only [mem_insert, mem_singleton] at hzB'
            rcases hzB' with hzB' | hzB'
            · subst z; exact hno.1 ((H.mem_neighborFinset b u).mp hz)
            · subst z; exact hno.2 ((H.mem_neighborFinset b v).mp hz)
          have := Finset.card_le_card hsub
          change 3 ≤ (H.neighborFinset b).card at hdb; omega
        have hgo6 : ∀ p q : Fin 6, p ∈ B' → q ∈ B' → p ≠ q → H.Adj a p → H.Adj p q → H.Adj q b →
            (7 : ℝ) / 3 ≤ fdn H := by
          intro p q hpB hqB hpq hap hpq_a hqb
          have hpab := hB'_ne_ab p hpB; have hqab := hB'_ne_ab q hqB
          have hnd6 : [a, b, s0, s1, p, q].Nodup := by
            simp [hab_ne, hs0.1.symm, hs1.1.symm, hpab.1.symm, hqab.1.symm,
              hs0.2.symm, hs1.2.symm, hpab.2.symm, hqab.2.symm, hs01, hpq,
              hdisj_SB s0 (hSe ▸ by simp) p hpB, hdisj_SB s0 (hSe ▸ by simp) q hqB,
              hdisj_SB s1 (hSe ▸ by simp) p hpB, hdisj_SB s1 (hSe ▸ by simp) q hqB]
          refine case_g6_A2_2ab H [a, b, s0, s1, p, q] rfl hnd6 fun e he => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hSab_adj s0 (hSe ▸ by simp)).1
          · exact (hSab_adj s0 (hSe ▸ by simp)).2
          · exact (hSab_adj s1 (hSe ▸ by simp)).1
          · exact (hSab_adj s1 (hSe ▸ by simp)).2
          · exact hap
          · exact hpq_a
          · exact hqb
        rcases ha_uv with hau | hav <;> rcases hb_uv with hbu | hbv
        · exact (hB'_notBoth u huB' ⟨hau, hbu⟩).elim
        · exact hgo6 u v huB' hvB' huv_ne hau huv_adj hbv.symm
        · exact hgo6 v u hvB' huB' huv_ne.symm hav huv_adj.symm hbu.symm
        · exact (hB'_notBoth v hvB' ⟨hav, hbv⟩).elim
      · -- n = 7, k = 3, m = 2
        have hn7' : n = 7 := by omega
        subst hn7'
        have hk3 : Sab.card = 3 := by omega
        obtain ⟨s0, s1, s2, hs01, hs02, hs12, hSe⟩ := card_eq_three_elems hk3
        have hs0 := hSab_ne_ab s0 (hSe ▸ by simp)
        have hs1 := hSab_ne_ab s1 (hSe ▸ by simp)
        have hs2 := hSab_ne_ab s2 (hSe ▸ by simp)
        have hgo_ab : ∀ p q : Fin 7, p ∈ B' → q ∈ B' → p ≠ q → H.Adj a p → H.Adj p q → H.Adj q b →
            (7 : ℝ) / 3 ≤ fdn H := by
          intro p q hpB hqB hpq hap hpq_a hqb
          have hpab := hB'_ne_ab p hpB; have hqab := hB'_ne_ab q hqB
          have hnd7 : [a, b, s0, s1, s2, p, q].Nodup := by
            simp [hab_ne, hs0.1.symm, hs1.1.symm, hs2.1.symm, hpab.1.symm, hqab.1.symm,
              hs0.2.symm, hs1.2.symm, hs2.2.symm, hpab.2.symm, hqab.2.symm,
              hs01, hs02, hs12, hpq,
              hdisj_SB s0 (hSe ▸ by simp) p hpB, hdisj_SB s0 (hSe ▸ by simp) q hqB,
              hdisj_SB s1 (hSe ▸ by simp) p hpB, hdisj_SB s1 (hSe ▸ by simp) q hqB,
              hdisj_SB s2 (hSe ▸ by simp) p hpB, hdisj_SB s2 (hSe ▸ by simp) q hqB]
          refine case_g7_A2_3ab H [a, b, s0, s1, s2, p, q] rfl hnd7 fun e he => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hSab_adj s0 (hSe ▸ by simp)).1
          · exact (hSab_adj s0 (hSe ▸ by simp)).2
          · exact (hSab_adj s1 (hSe ▸ by simp)).1
          · exact (hSab_adj s1 (hSe ▸ by simp)).2
          · exact (hSab_adj s2 (hSe ▸ by simp)).1
          · exact (hSab_adj s2 (hSe ▸ by simp)).2
          · exact hap
          · exact hpq_a
          · exact hqb
        have hgo_aa : ∀ x y : Fin 7, x ≠ y →
            (∀ s ∈ Sab, H.Adj x s ∧ H.Adj y s) →
            (∀ s ∈ Sab, s ≠ x ∧ s ≠ y) →
            (u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y) →
            H.Adj x u → H.Adj u v → H.Adj v x → (7 : ℝ) / 3 ≤ fdn H := by
          intro x y hxy hSxy hSne hneuv hxu huv' hvx
          have hnd7 : [x, y, s0, s1, s2, u, v].Nodup := by
            have t0 := hSne s0 (hSe ▸ by simp)
            have t1 := hSne s1 (hSe ▸ by simp)
            have t2 := hSne s2 (hSe ▸ by simp)
            simp [hxy, t0.1.symm, t1.1.symm, t2.1.symm, hneuv.1.symm, hneuv.2.2.1.symm,
              t0.2.symm, t1.2.symm, t2.2.symm, hneuv.2.1.symm, hneuv.2.2.2.symm,
              hs01, hs02, hs12, huv_ne,
              hdisj_SB s0 (hSe ▸ by simp) u huB', hdisj_SB s0 (hSe ▸ by simp) v hvB',
              hdisj_SB s1 (hSe ▸ by simp) u huB', hdisj_SB s1 (hSe ▸ by simp) v hvB',
              hdisj_SB s2 (hSe ▸ by simp) u huB', hdisj_SB s2 (hSe ▸ by simp) v hvB']
          refine case_g7_A2_3aa H [x, y, s0, s1, s2, u, v] rfl hnd7 fun e he => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hSxy s0 (hSe ▸ by simp)).1
          · exact (hSxy s0 (hSe ▸ by simp)).2
          · exact (hSxy s1 (hSe ▸ by simp)).1
          · exact (hSxy s1 (hSe ▸ by simp)).2
          · exact (hSxy s2 (hSe ▸ by simp)).1
          · exact (hSxy s2 (hSe ▸ by simp)).2
          · exact hxu
          · exact huv'
          · exact hvx
        rcases hu_ab with hau | hbu <;> rcases hv_ab with hav | hbv
        · exact hgo_aa a b hab_ne hSab_adj hSab_ne_ab ⟨huab.1, huab.2, hvab.1, hvab.2⟩ hau huv_adj hav.symm
        · exact hgo_ab u v huB' hvB' huv_ne hau huv_adj hbv.symm
        · exact hgo_ab v u hvB' huB' huv_ne.symm hav huv_adj.symm hbu.symm
        · exact hgo_aa b a hab_ne.symm (fun s hs => (hSab_adj s hs).symm)
            (fun s hs => (hSab_ne_ab s hs).symm) ⟨huab.2, huab.1, hvab.2, hvab.1⟩ hbu huv_adj hbv.symm
    · -- B'.card = 3 or 4, so n = 7!
      have hn7' : n = 7 := by omega
      subst hn7'
      by_cases hm3 : B'.card = 3
      · have hk2 : Sab.card = 2 := by omega
        obtain ⟨s0, s1, hs01, hSe⟩ := Finset.card_eq_two.mp hk2
        have hs0 := hSab_ne_ab s0 (hSe ▸ by simp); have hs1 := hSab_ne_ab s1 (hSe ▸ by simp)
        -- a has a neighbor u in B' (since deg a >= 3 and Sab.card = 2)
        have ha_B' : (H.neighborFinset a ∩ B').Nonempty := by
          rw [← Finset.card_pos]
          have hsub : H.neighborFinset a ⊆ Sab ∪ (H.neighborFinset a ∩ B') := by
            intro z hz
            by_cases hzS : z ∈ Sab
            · exact mem_union_left _ hzS
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hNa_sub hz, hzS⟩⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          change 3 ≤ (H.neighborFinset a).card at hda; omega
        obtain ⟨u, hu⟩ := ha_B'
        have hau : H.Adj a u := (H.mem_neighborFinset a u).mp (mem_inter.mp hu).1
        have huB' : u ∈ B' := (mem_inter.mp hu).2
        have huab := hB'_ne_ab u huB'
        obtain ⟨v, hva, huv, hnb_u⟩ := other_neighbor_of_deg2 H (hdeg2 u huab.1 huab.2) hau.symm
        have hvB' : v ∈ B' := by
          rcases hB'_nb u huB' v huv with rfl | rfl | hv'
          · exact (hva rfl).elim
          · exact (hB'_notBoth u huB' ⟨hau, huv.symm⟩).elim
          · exact hv'
        have huv_ne : u ≠ v := huv.ne
        have hvab := hB'_ne_ab v hvB'
        have hrem1 : ((B'.erase u).erase v).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, hvB'⟩), card_erase_of_mem huB', hm3]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
        have hwm : w ∈ (B'.erase u).erase v := hw_eq ▸ mem_singleton_self w
        have hwv_ne : w ≠ v := (mem_erase.mp hwm).1
        have hwu_ne : w ≠ u := (mem_erase.mp (mem_erase.mp hwm).2).1
        have hwB' : w ∈ B' := (mem_erase.mp (mem_erase.mp hwm).2).2
        have hwab := hB'_ne_ab w hwB'
        have hB'_e : B' = {u, v, w} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · rw [card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]), card_pair hwv_ne.symm, hm3]
        -- b has a neighbor in B' = {u, v, w}
        have hb_B' : (H.neighborFinset b ∩ B').Nonempty := by
          rw [← Finset.card_pos]
          have hsub : H.neighborFinset b ⊆ Sab ∪ (H.neighborFinset b ∩ B') := by
            intro z hz
            by_cases hzS : z ∈ Sab
            · exact mem_union_left _ hzS
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hNb_sub hz, hzS⟩⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          change 3 ≤ (H.neighborFinset b).card at hdb; omega
        obtain ⟨t, ht⟩ := hb_B'
        have hbt : H.Adj b t := (H.mem_neighborFinset b t).mp (mem_inter.mp ht).1
        have htB' : t ∈ B' := (mem_inter.mp ht).2
        have hbw : H.Adj b w := by
          rw [hB'_e] at htB'; simp only [mem_insert, mem_singleton] at htB'
          rcases htB' with htB' | htB' | htB'
          · subst t; exact (hB'_notBoth u huB' ⟨hau, hbt⟩).elim
          · subst t
            exfalso
            -- If b ~ v, then v's 2 neighbors are {u, b}, so w has neighbors only in {a, b} -> w in Sab!
            have hnb_w : H.neighborFinset w ⊆ {a, b} := by
              intro z hz
              have hwz := (H.mem_neighborFinset w z).mp hz
              rcases hB'_nb w hwB' z hwz with rfl | rfl | hz'
              · simp
              · simp
              · rw [hB'_e] at hz'; simp only [mem_insert, mem_singleton] at hz'
                rcases hz' with hz' | hz' | hz'
                · subst z
                  rcases hnb_u w hwz.symm with h | h
                  · exact (hwab.1 h).elim
                  · exact (hwv_ne h).elim
                · subst z
                  rcases degree2_neighbors_eq H (hdeg2 v hvab.1 hvab.2) huv.symm hbt.symm huab.2 w hwz.symm with h | h
                  · exact (hwu_ne h).elim
                  · exact (hwab.2 h).elim
                · subst z; exact (hwz.ne rfl).elim
            have heq : H.neighborFinset w = {a, b} :=
              Finset.eq_of_subset_of_card_le hnb_w (by rw [card_pair hab_ne]; change 2 ≤ H.degree w; rw [hdeg2 w hwab.1 hwab.2])
            exact hB'_notBoth w hwB'
              ⟨((H.mem_neighborFinset w a).mp (heq ▸ by simp)).symm,
               ((H.mem_neighborFinset w b).mp (heq ▸ by simp)).symm⟩
          · subst t; exact hbt
        -- Now w's other neighbor besides b must be v
        obtain ⟨z, hzb, hwz, _⟩ := other_neighbor_of_deg2 H (hdeg2 w hwab.1 hwab.2) hbw.symm
        have hvw : H.Adj v w := by
          rcases hB'_nb w hwB' z hwz with rfl | rfl | hz'
          · exact (hB'_notBoth w hwB' ⟨hwz.symm, hbw⟩).elim
          · exact (hzb rfl).elim
          · rw [hB'_e] at hz'; simp only [mem_insert, mem_singleton] at hz'
            rcases hz' with hz' | hz' | hz'
            · subst z
              rcases hnb_u w hwz.symm with h | h
              · exact (hwab.1 h).elim
              · exact (hwv_ne h).elim
            · subst z; exact hwz.symm
            · subst z; exact (hwz.ne rfl).elim
        have hnd7 : [a, b, s0, s1, u, v, w].Nodup := by
          simp [hab_ne, hs0.1.symm, hs1.1.symm, huab.1.symm, hvab.1.symm, hwab.1.symm,
            hs0.2.symm, hs1.2.symm, huab.2.symm, hvab.2.symm, hwab.2.symm,
            hs01, huv_ne, hwu_ne.symm, hwv_ne.symm,
            hdisj_SB s0 (hSe ▸ by simp) u huB', hdisj_SB s0 (hSe ▸ by simp) v hvB', hdisj_SB s0 (hSe ▸ by simp) w hwB',
            hdisj_SB s1 (hSe ▸ by simp) u huB', hdisj_SB s1 (hSe ▸ by simp) v hvB', hdisj_SB s1 (hSe ▸ by simp) w hwB']
        refine case_g7_A2_2ab3 H [a, b, s0, s1, u, v, w] rfl hnd7 fun e he => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hSab_adj s0 (hSe ▸ by simp)).1
        · exact (hSab_adj s0 (hSe ▸ by simp)).2
        · exact (hSab_adj s1 (hSe ▸ by simp)).1
        · exact (hSab_adj s1 (hSe ▸ by simp)).2
        · exact hau
        · exact huv
        · exact hvw
        · exact hbw.symm
      · -- m = 4, k = 1, n = 7
        have hm4 : B'.card = 4 := by omega
        have hk1 : Sab.card = 1 := by omega
        have hNa_u : H.neighborFinset a ⊆ Sab ∪ B' := fun z hz => by
          by_cases hzS : z ∈ Sab
          · exact mem_union_left _ hzS
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hNa_sub hz, hzS⟩)
        have hNb_u : H.neighborFinset b ⊆ Sab ∪ B' := fun z hz => by
          by_cases hzS : z ∈ Sab
          · exact mem_union_left _ hzS
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hNb_sub hz, hzS⟩)
        exact solve_A2_nonadj_m4 H hab_ne hda hdb hdeg2 Sab B' hNa_u hNb_u
          hSab_adj hB'_nb hB'_notBoth hdisj_SB hB'_ne_ab hSab_ne_ab hm4 hk1

/-! ### Part 10: Main assembly on Fin n -/

private lemma solve_fin {n : ℕ} (hn7 : n ≤ 7)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v)
    (hnotC4 : ¬ (n = 4 ∧ ∀ v, G.degree v = 2)) :
    (7 : ℝ) / 3 ≤ fdn G := by
  have : Nonempty (Fin n) := hconn.nonempty
  have hn3 : 3 ≤ n := by
    obtain ⟨v0⟩ := ‹Nonempty (Fin n)›
    have hlt := G.degree_lt_card_verts v0
    rw [Fintype.card_fin] at hlt
    have := hdeg v0
    omega
  by_cases hn3' : n = 3
  · subst hn3'; exact solve_n3 G hdeg
  by_cases hn4' : n = 4
  · subst hn4'; exact solve_n4 G hdeg (fun h => hnotC4 ⟨rfl, h⟩)
  have hn5 : 5 ≤ n := by omega
  obtain ⟨H, _, hHG, hHc, hHd, hHmin⟩ := exists_minimal_spanning G hconn hdeg
  refine (le_trans ?_ (fdn_mono (by omega) hHG))
  let A := Finset.univ.filter fun v => 3 ≤ H.degree v
  have hA_le2 : A.card ≤ 2 := card_highDeg_le_two hn7 H hHc hHd hHmin
  by_cases hA0 : A.card = 0
  · have hdeg2 : ∀ v, H.degree v = 2 := by
      intro v
      have hnv : v ∉ A := by rw [Finset.card_eq_zero.mp hA0]; simp
      have h3 : ¬ (3 ≤ H.degree v) := fun h => hnv (mem_filter.mpr ⟨mem_univ v, h⟩)
      have := hHd v; omega
    exact solve_A0 hn5 hn7 H hHc hdeg2
  · by_cases hA1 : A.card = 1
    · obtain ⟨a, hAe⟩ := Finset.card_eq_one.mp hA1
      have haA : a ∈ A := hAe ▸ mem_singleton_self a
      have hda : 3 ≤ H.degree a := (mem_filter.mp haA).2
      have hdeg2 : ∀ v, v ≠ a → H.degree v = 2 := by
        intro v hva
        have hnv : v ∉ A := by rw [hAe]; simpa using hva
        have h3 : ¬ (3 ≤ H.degree v) := fun h => hnv (mem_filter.mpr ⟨mem_univ v, h⟩)
        have := hHd v; omega
      exact solve_A1 hn5 hn7 H hHc a hda hdeg2
    · have hA2 : A.card = 2 := by omega
      obtain ⟨a, b, hab_ne, hAe⟩ := Finset.card_eq_two.mp hA2
      have haA : a ∈ A := hAe ▸ by simp
      have hbA : b ∈ A := hAe ▸ by simp
      have hda : 3 ≤ H.degree a := (mem_filter.mp haA).2
      have hdb : 3 ≤ H.degree b := (mem_filter.mp hbA).2
      have hdeg2 : ∀ v, v ≠ a → v ≠ b → H.degree v = 2 := by
        intro v hva hvb
        have hnv : v ∉ A := by rw [hAe]; simp [hva, hvb]
        have h3 : ¬ (3 ≤ H.degree v) := fun h => hnv (mem_filter.mpr ⟨mem_univ v, h⟩)
        have := hHd v; omega
      by_cases hab : H.Adj a b
      · exact solve_A2_bridge hn5 hn7 H hHc hHd hab hda hdb hdeg2 (hHmin a b hab hda hdb)
      · exact solve_A2_nonadj hn5 hn7 H hab_ne hab hda hdb hdeg2

end OMA.Arxiv230211668H2

theorem OMA.solution : OMA.R_arxiv_2302_11668_R1.H2 := by
  classical
  intro V _ _ G _ hconn hdeg hcard hnotC4
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap e
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hconn.nonempty
  have hdeg_eq : ∀ v : Fin n, G'.degree v = G.degree (e v) := by
    intro v
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
    · exact (G.mem_neighborFinset ..).mpr ((G'.mem_neighborFinset ..).mp hx)
    · exact (G'.mem_neighborFinset ..).mpr (by simpa [G', SimpleGraph.comap_adj] using (G.mem_neighborFinset ..).mp hy)
  have hconn' : G'.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hconn (e x) (e y)
    have hwalk : ∀ {a b : V}, G.Walk a b → G'.Reachable (e.symm a) (e.symm b) := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have h' : G'.Adj (e.symm u) (e.symm v) := by simpa [G', SimpleGraph.comap_adj] using hadj
        exact h'.reachable.trans ih
    simpa using hwalk p
  have hdeg' : ∀ v : Fin n, 2 ≤ G'.degree v := fun v => hdeg_eq v ▸ hdeg (e v)
  have hnotC4' : ¬ (n = 4 ∧ ∀ v : Fin n, G'.degree v = 2) := by
    rintro ⟨h4, hall⟩
    exact hnotC4 ⟨h4, fun y => by have := hall (e.symm y); rw [hdeg_eq, e.apply_symm_apply] at this; exact this⟩
  exact (OMA.Arxiv230211668H2.solve_fin hcard G' hconn' hdeg' hnotC4').trans
    (OMA.Arxiv230211668H2.fdn_comap_le hn_pos G e)
