import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 1219..1271 (53 hosts). -/
private theorem h_1219 : hostCertOK (hostAt 1219) = true := by decide +kernel
private theorem h_1220 : hostCertOK (hostAt 1220) = true := by decide +kernel
private theorem h_1221 : hostCertOK (hostAt 1221) = true := by decide +kernel
private theorem h_1222 : hostCertOK (hostAt 1222) = true := by decide +kernel
private theorem h_1223 : hostCertOK (hostAt 1223) = true := by decide +kernel
private theorem h_1224 : hostCertOK (hostAt 1224) = true := by decide +kernel
private theorem h_1225 : hostCertOK (hostAt 1225) = true := by decide +kernel
private theorem h_1226 : hostCertOK (hostAt 1226) = true := by decide +kernel
private theorem h_1227 : hostCertOK (hostAt 1227) = true := by decide +kernel
private theorem h_1228 : hostCertOK (hostAt 1228) = true := by decide +kernel
private theorem h_1229 : hostCertOK (hostAt 1229) = true := by decide +kernel
private theorem h_1230 : hostCertOK (hostAt 1230) = true := by decide +kernel
private theorem h_1231 : hostCertOK (hostAt 1231) = true := by decide +kernel
private theorem h_1232 : hostCertOK (hostAt 1232) = true := by decide +kernel
private theorem h_1233 : hostCertOK (hostAt 1233) = true := by decide +kernel
private theorem h_1234 : hostCertOK (hostAt 1234) = true := by decide +kernel
private theorem h_1235 : hostCertOK (hostAt 1235) = true := by decide +kernel
private theorem h_1236 : hostCertOK (hostAt 1236) = true := by decide +kernel
private theorem h_1237 : hostCertOK (hostAt 1237) = true := by decide +kernel
private theorem h_1238 : hostCertOK (hostAt 1238) = true := by decide +kernel
private theorem h_1239 : hostCertOK (hostAt 1239) = true := by decide +kernel
private theorem h_1240 : hostCertOK (hostAt 1240) = true := by decide +kernel
private theorem h_1241 : hostCertOK (hostAt 1241) = true := by decide +kernel
private theorem h_1242 : hostCertOK (hostAt 1242) = true := by decide +kernel
private theorem h_1243 : hostCertOK (hostAt 1243) = true := by decide +kernel
private theorem h_1244 : hostCertOK (hostAt 1244) = true := by decide +kernel
private theorem h_1245 : hostCertOK (hostAt 1245) = true := by decide +kernel
private theorem h_1246 : hostCertOK (hostAt 1246) = true := by decide +kernel
private theorem h_1247 : hostCertOK (hostAt 1247) = true := by decide +kernel
private theorem h_1248 : hostCertOK (hostAt 1248) = true := by decide +kernel
private theorem h_1249 : hostCertOK (hostAt 1249) = true := by decide +kernel
private theorem h_1250 : hostCertOK (hostAt 1250) = true := by decide +kernel
private theorem h_1251 : hostCertOK (hostAt 1251) = true := by decide +kernel
private theorem h_1252 : hostCertOK (hostAt 1252) = true := by decide +kernel
private theorem h_1253 : hostCertOK (hostAt 1253) = true := by decide +kernel
private theorem h_1254 : hostCertOK (hostAt 1254) = true := by decide +kernel
private theorem h_1255 : hostCertOK (hostAt 1255) = true := by decide +kernel
private theorem h_1256 : hostCertOK (hostAt 1256) = true := by decide +kernel
private theorem h_1257 : hostCertOK (hostAt 1257) = true := by decide +kernel
private theorem h_1258 : hostCertOK (hostAt 1258) = true := by decide +kernel
private theorem h_1259 : hostCertOK (hostAt 1259) = true := by decide +kernel
private theorem h_1260 : hostCertOK (hostAt 1260) = true := by decide +kernel
private theorem h_1261 : hostCertOK (hostAt 1261) = true := by decide +kernel
private theorem h_1262 : hostCertOK (hostAt 1262) = true := by decide +kernel
private theorem h_1263 : hostCertOK (hostAt 1263) = true := by decide +kernel
private theorem h_1264 : hostCertOK (hostAt 1264) = true := by decide +kernel
private theorem h_1265 : hostCertOK (hostAt 1265) = true := by decide +kernel
private theorem h_1266 : hostCertOK (hostAt 1266) = true := by decide +kernel
private theorem h_1267 : hostCertOK (hostAt 1267) = true := by decide +kernel
private theorem h_1268 : hostCertOK (hostAt 1268) = true := by decide +kernel
private theorem h_1269 : hostCertOK (hostAt 1269) = true := by decide +kernel
private theorem h_1270 : hostCertOK (hostAt 1270) = true := by decide +kernel
private theorem h_1271 : hostCertOK (hostAt 1271) = true := by decide +kernel

theorem shard24_ok (i : Nat) (hlo : 1219 ≤ i) (hhi : i < 1272) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 1219 < 53 := by omega
  have heq : i = 1219 + (i - 1219) := by omega
  rw [heq]
  match i - 1219, hd with
  | 0, _ => exact h_1219
  | 1, _ => exact h_1220
  | 2, _ => exact h_1221
  | 3, _ => exact h_1222
  | 4, _ => exact h_1223
  | 5, _ => exact h_1224
  | 6, _ => exact h_1225
  | 7, _ => exact h_1226
  | 8, _ => exact h_1227
  | 9, _ => exact h_1228
  | 10, _ => exact h_1229
  | 11, _ => exact h_1230
  | 12, _ => exact h_1231
  | 13, _ => exact h_1232
  | 14, _ => exact h_1233
  | 15, _ => exact h_1234
  | 16, _ => exact h_1235
  | 17, _ => exact h_1236
  | 18, _ => exact h_1237
  | 19, _ => exact h_1238
  | 20, _ => exact h_1239
  | 21, _ => exact h_1240
  | 22, _ => exact h_1241
  | 23, _ => exact h_1242
  | 24, _ => exact h_1243
  | 25, _ => exact h_1244
  | 26, _ => exact h_1245
  | 27, _ => exact h_1246
  | 28, _ => exact h_1247
  | 29, _ => exact h_1248
  | 30, _ => exact h_1249
  | 31, _ => exact h_1250
  | 32, _ => exact h_1251
  | 33, _ => exact h_1252
  | 34, _ => exact h_1253
  | 35, _ => exact h_1254
  | 36, _ => exact h_1255
  | 37, _ => exact h_1256
  | 38, _ => exact h_1257
  | 39, _ => exact h_1258
  | 40, _ => exact h_1259
  | 41, _ => exact h_1260
  | 42, _ => exact h_1261
  | 43, _ => exact h_1262
  | 44, _ => exact h_1263
  | 45, _ => exact h_1264
  | 46, _ => exact h_1265
  | 47, _ => exact h_1266
  | 48, _ => exact h_1267
  | 49, _ => exact h_1268
  | 50, _ => exact h_1269
  | 51, _ => exact h_1270
  | 52, _ => exact h_1271
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
