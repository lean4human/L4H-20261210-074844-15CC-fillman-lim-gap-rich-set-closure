-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Analytic.Spectral.FillmanLimGapRichClosures

open D5.S3.Analytic.Spectral

private theorem fillmanLimGapRich_iff_upstream {k : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin k))) :
    fillmanLimGapRich X ↔ FillmanLimGapRichWords.GapRich X := by
  unfold fillmanLimGapRich FillmanLimGapRichWords.GapRich
  unfold fillmanLimGapRichWithExceptionalSet FillmanLimGapRichWords.GapRichWithExceptionalSet
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, ?_⟩
    intro E hE x hx ε hε
    obtain ⟨y, hy, hd, ht⟩ := h E hE ⟨x.length, x.letter⟩ hx ε hε
    exact ⟨⟨y.length, y.letter⟩, hy, hd, ht⟩
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, ?_⟩
    intro E hE x hx ε hε
    obtain ⟨y, hy, hd, ht⟩ := h E hE ⟨x.length, x.letter⟩ hx ε hε
    exact ⟨⟨y.length, y.letter⟩, hy, hd, ht⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, FillmanLimGapRichClosures.claim,
    ← fillmanLimGapRich_iff_upstream, fillmanLimCartesianProduct,
    FillmanLimGapRichWords.cartesianProduct] using FillmanLimGapRichClosures.result
