import Target
import TightFrame
import Chunk14

theorem wishpool_solution : wishpool_target_prop :=
  AxesEq.of_elliptope (ElliptopeSix.contraction_six SixAxes.Replay.verified)
