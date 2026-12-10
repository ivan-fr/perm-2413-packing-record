import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 1007..1059 (53 hosts). -/
private theorem h_1007 : hostCertOK (hostAt 1007) = true := by decide +kernel
private theorem h_1008 : hostCertOK (hostAt 1008) = true := by decide +kernel
private theorem h_1009 : hostCertOK (hostAt 1009) = true := by decide +kernel
private theorem h_1010 : hostCertOK (hostAt 1010) = true := by decide +kernel
private theorem h_1011 : hostCertOK (hostAt 1011) = true := by decide +kernel
private theorem h_1012 : hostCertOK (hostAt 1012) = true := by decide +kernel
private theorem h_1013 : hostCertOK (hostAt 1013) = true := by decide +kernel
private theorem h_1014 : hostCertOK (hostAt 1014) = true := by decide +kernel
private theorem h_1015 : hostCertOK (hostAt 1015) = true := by decide +kernel
private theorem h_1016 : hostCertOK (hostAt 1016) = true := by decide +kernel
private theorem h_1017 : hostCertOK (hostAt 1017) = true := by decide +kernel
private theorem h_1018 : hostCertOK (hostAt 1018) = true := by decide +kernel
private theorem h_1019 : hostCertOK (hostAt 1019) = true := by decide +kernel
private theorem h_1020 : hostCertOK (hostAt 1020) = true := by decide +kernel
private theorem h_1021 : hostCertOK (hostAt 1021) = true := by decide +kernel
private theorem h_1022 : hostCertOK (hostAt 1022) = true := by decide +kernel
private theorem h_1023 : hostCertOK (hostAt 1023) = true := by decide +kernel
private theorem h_1024 : hostCertOK (hostAt 1024) = true := by decide +kernel
private theorem h_1025 : hostCertOK (hostAt 1025) = true := by decide +kernel
private theorem h_1026 : hostCertOK (hostAt 1026) = true := by decide +kernel
private theorem h_1027 : hostCertOK (hostAt 1027) = true := by decide +kernel
private theorem h_1028 : hostCertOK (hostAt 1028) = true := by decide +kernel
private theorem h_1029 : hostCertOK (hostAt 1029) = true := by decide +kernel
private theorem h_1030 : hostCertOK (hostAt 1030) = true := by decide +kernel
private theorem h_1031 : hostCertOK (hostAt 1031) = true := by decide +kernel
private theorem h_1032 : hostCertOK (hostAt 1032) = true := by decide +kernel
private theorem h_1033 : hostCertOK (hostAt 1033) = true := by decide +kernel
private theorem h_1034 : hostCertOK (hostAt 1034) = true := by decide +kernel
private theorem h_1035 : hostCertOK (hostAt 1035) = true := by decide +kernel
private theorem h_1036 : hostCertOK (hostAt 1036) = true := by decide +kernel
private theorem h_1037 : hostCertOK (hostAt 1037) = true := by decide +kernel
private theorem h_1038 : hostCertOK (hostAt 1038) = true := by decide +kernel
private theorem h_1039 : hostCertOK (hostAt 1039) = true := by decide +kernel
private theorem h_1040 : hostCertOK (hostAt 1040) = true := by decide +kernel
private theorem h_1041 : hostCertOK (hostAt 1041) = true := by decide +kernel
private theorem h_1042 : hostCertOK (hostAt 1042) = true := by decide +kernel
private theorem h_1043 : hostCertOK (hostAt 1043) = true := by decide +kernel
private theorem h_1044 : hostCertOK (hostAt 1044) = true := by decide +kernel
private theorem h_1045 : hostCertOK (hostAt 1045) = true := by decide +kernel
private theorem h_1046 : hostCertOK (hostAt 1046) = true := by decide +kernel
private theorem h_1047 : hostCertOK (hostAt 1047) = true := by decide +kernel
private theorem h_1048 : hostCertOK (hostAt 1048) = true := by decide +kernel
private theorem h_1049 : hostCertOK (hostAt 1049) = true := by decide +kernel
private theorem h_1050 : hostCertOK (hostAt 1050) = true := by decide +kernel
private theorem h_1051 : hostCertOK (hostAt 1051) = true := by decide +kernel
private theorem h_1052 : hostCertOK (hostAt 1052) = true := by decide +kernel
private theorem h_1053 : hostCertOK (hostAt 1053) = true := by decide +kernel
private theorem h_1054 : hostCertOK (hostAt 1054) = true := by decide +kernel
private theorem h_1055 : hostCertOK (hostAt 1055) = true := by decide +kernel
private theorem h_1056 : hostCertOK (hostAt 1056) = true := by decide +kernel
private theorem h_1057 : hostCertOK (hostAt 1057) = true := by decide +kernel
private theorem h_1058 : hostCertOK (hostAt 1058) = true := by decide +kernel
private theorem h_1059 : hostCertOK (hostAt 1059) = true := by decide +kernel

theorem shard20_ok (i : Nat) (hlo : 1007 ≤ i) (hhi : i < 1060) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 1007 < 53 := by omega
  have heq : i = 1007 + (i - 1007) := by omega
  rw [heq]
  match i - 1007, hd with
  | 0, _ => exact h_1007
  | 1, _ => exact h_1008
  | 2, _ => exact h_1009
  | 3, _ => exact h_1010
  | 4, _ => exact h_1011
  | 5, _ => exact h_1012
  | 6, _ => exact h_1013
  | 7, _ => exact h_1014
  | 8, _ => exact h_1015
  | 9, _ => exact h_1016
  | 10, _ => exact h_1017
  | 11, _ => exact h_1018
  | 12, _ => exact h_1019
  | 13, _ => exact h_1020
  | 14, _ => exact h_1021
  | 15, _ => exact h_1022
  | 16, _ => exact h_1023
  | 17, _ => exact h_1024
  | 18, _ => exact h_1025
  | 19, _ => exact h_1026
  | 20, _ => exact h_1027
  | 21, _ => exact h_1028
  | 22, _ => exact h_1029
  | 23, _ => exact h_1030
  | 24, _ => exact h_1031
  | 25, _ => exact h_1032
  | 26, _ => exact h_1033
  | 27, _ => exact h_1034
  | 28, _ => exact h_1035
  | 29, _ => exact h_1036
  | 30, _ => exact h_1037
  | 31, _ => exact h_1038
  | 32, _ => exact h_1039
  | 33, _ => exact h_1040
  | 34, _ => exact h_1041
  | 35, _ => exact h_1042
  | 36, _ => exact h_1043
  | 37, _ => exact h_1044
  | 38, _ => exact h_1045
  | 39, _ => exact h_1046
  | 40, _ => exact h_1047
  | 41, _ => exact h_1048
  | 42, _ => exact h_1049
  | 43, _ => exact h_1050
  | 44, _ => exact h_1051
  | 45, _ => exact h_1052
  | 46, _ => exact h_1053
  | 47, _ => exact h_1054
  | 48, _ => exact h_1055
  | 49, _ => exact h_1056
  | 50, _ => exact h_1057
  | 51, _ => exact h_1058
  | 52, _ => exact h_1059
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
