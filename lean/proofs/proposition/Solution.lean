import Target
import CGraphGap

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, CGraphResolvent.left_sharp, CGraphResolvent.right_endpoint⟩
  intro lam hleft hright
  exact CGraphResolvent.gap_closed_left lam hleft.le hright
