import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 636..688 (53 hosts). -/
private theorem h_636 : hostCertOK (hostAt 636) = true := by decide +kernel
private theorem h_637 : hostCertOK (hostAt 637) = true := by decide +kernel
private theorem h_638 : hostCertOK (hostAt 638) = true := by decide +kernel
private theorem h_639 : hostCertOK (hostAt 639) = true := by decide +kernel
private theorem h_640 : hostCertOK (hostAt 640) = true := by decide +kernel
private theorem h_641 : hostCertOK (hostAt 641) = true := by decide +kernel
private theorem h_642 : hostCertOK (hostAt 642) = true := by decide +kernel
private theorem h_643 : hostCertOK (hostAt 643) = true := by decide +kernel
private theorem h_644 : hostCertOK (hostAt 644) = true := by decide +kernel
private theorem h_645 : hostCertOK (hostAt 645) = true := by decide +kernel
private theorem h_646 : hostCertOK (hostAt 646) = true := by decide +kernel
private theorem h_647 : hostCertOK (hostAt 647) = true := by decide +kernel
private theorem h_648 : hostCertOK (hostAt 648) = true := by decide +kernel
private theorem h_649 : hostCertOK (hostAt 649) = true := by decide +kernel
private theorem h_650 : hostCertOK (hostAt 650) = true := by decide +kernel
private theorem h_651 : hostCertOK (hostAt 651) = true := by decide +kernel
private theorem h_652 : hostCertOK (hostAt 652) = true := by decide +kernel
private theorem h_653 : hostCertOK (hostAt 653) = true := by decide +kernel
private theorem h_654 : hostCertOK (hostAt 654) = true := by decide +kernel
private theorem h_655 : hostCertOK (hostAt 655) = true := by decide +kernel
private theorem h_656 : hostCertOK (hostAt 656) = true := by decide +kernel
private theorem h_657 : hostCertOK (hostAt 657) = true := by decide +kernel
private theorem h_658 : hostCertOK (hostAt 658) = true := by decide +kernel
private theorem h_659 : hostCertOK (hostAt 659) = true := by decide +kernel
private theorem h_660 : hostCertOK (hostAt 660) = true := by decide +kernel
private theorem h_661 : hostCertOK (hostAt 661) = true := by decide +kernel
private theorem h_662 : hostCertOK (hostAt 662) = true := by decide +kernel
private theorem h_663 : hostCertOK (hostAt 663) = true := by decide +kernel
private theorem h_664 : hostCertOK (hostAt 664) = true := by decide +kernel
private theorem h_665 : hostCertOK (hostAt 665) = true := by decide +kernel
private theorem h_666 : hostCertOK (hostAt 666) = true := by decide +kernel
private theorem h_667 : hostCertOK (hostAt 667) = true := by decide +kernel
private theorem h_668 : hostCertOK (hostAt 668) = true := by decide +kernel
private theorem h_669 : hostCertOK (hostAt 669) = true := by decide +kernel
private theorem h_670 : hostCertOK (hostAt 670) = true := by decide +kernel
private theorem h_671 : hostCertOK (hostAt 671) = true := by decide +kernel
private theorem h_672 : hostCertOK (hostAt 672) = true := by decide +kernel
private theorem h_673 : hostCertOK (hostAt 673) = true := by decide +kernel
private theorem h_674 : hostCertOK (hostAt 674) = true := by decide +kernel
private theorem h_675 : hostCertOK (hostAt 675) = true := by decide +kernel
private theorem h_676 : hostCertOK (hostAt 676) = true := by decide +kernel
private theorem h_677 : hostCertOK (hostAt 677) = true := by decide +kernel
private theorem h_678 : hostCertOK (hostAt 678) = true := by decide +kernel
private theorem h_679 : hostCertOK (hostAt 679) = true := by decide +kernel
private theorem h_680 : hostCertOK (hostAt 680) = true := by decide +kernel
private theorem h_681 : hostCertOK (hostAt 681) = true := by decide +kernel
private theorem h_682 : hostCertOK (hostAt 682) = true := by decide +kernel
private theorem h_683 : hostCertOK (hostAt 683) = true := by decide +kernel
private theorem h_684 : hostCertOK (hostAt 684) = true := by decide +kernel
private theorem h_685 : hostCertOK (hostAt 685) = true := by decide +kernel
private theorem h_686 : hostCertOK (hostAt 686) = true := by decide +kernel
private theorem h_687 : hostCertOK (hostAt 687) = true := by decide +kernel
private theorem h_688 : hostCertOK (hostAt 688) = true := by decide +kernel

theorem shard13_ok (i : Nat) (hlo : 636 ≤ i) (hhi : i < 689) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 636 < 53 := by omega
  have heq : i = 636 + (i - 636) := by omega
  rw [heq]
  match i - 636, hd with
  | 0, _ => exact h_636
  | 1, _ => exact h_637
  | 2, _ => exact h_638
  | 3, _ => exact h_639
  | 4, _ => exact h_640
  | 5, _ => exact h_641
  | 6, _ => exact h_642
  | 7, _ => exact h_643
  | 8, _ => exact h_644
  | 9, _ => exact h_645
  | 10, _ => exact h_646
  | 11, _ => exact h_647
  | 12, _ => exact h_648
  | 13, _ => exact h_649
  | 14, _ => exact h_650
  | 15, _ => exact h_651
  | 16, _ => exact h_652
  | 17, _ => exact h_653
  | 18, _ => exact h_654
  | 19, _ => exact h_655
  | 20, _ => exact h_656
  | 21, _ => exact h_657
  | 22, _ => exact h_658
  | 23, _ => exact h_659
  | 24, _ => exact h_660
  | 25, _ => exact h_661
  | 26, _ => exact h_662
  | 27, _ => exact h_663
  | 28, _ => exact h_664
  | 29, _ => exact h_665
  | 30, _ => exact h_666
  | 31, _ => exact h_667
  | 32, _ => exact h_668
  | 33, _ => exact h_669
  | 34, _ => exact h_670
  | 35, _ => exact h_671
  | 36, _ => exact h_672
  | 37, _ => exact h_673
  | 38, _ => exact h_674
  | 39, _ => exact h_675
  | 40, _ => exact h_676
  | 41, _ => exact h_677
  | 42, _ => exact h_678
  | 43, _ => exact h_679
  | 44, _ => exact h_680
  | 45, _ => exact h_681
  | 46, _ => exact h_682
  | 47, _ => exact h_683
  | 48, _ => exact h_684
  | 49, _ => exact h_685
  | 50, _ => exact h_686
  | 51, _ => exact h_687
  | 52, _ => exact h_688
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
