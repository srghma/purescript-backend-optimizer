const fs = require('fs');
const path = require('path');

const srcDir = path.join(__dirname, 'backend-es/test-snapshots/src');
const outDir = path.join(__dirname, 'backend-es/test-snapshots/snapshots-out');

function getFiles(dir, ext) {
  if (!fs.existsSync(dir)) return new Set();
  return new Set(
    fs.readdirSync(dir)
      .filter(file => file.endsWith(ext))
      .map(file => path.basename(file, ext))
  );
}

const pursFiles = getFiles(srcDir, '.purs');
const jsFiles = getFiles(outDir, '.js');

const missingSnapshots = [...pursFiles].filter(f => !jsFiles.has(f));
const orphanSnapshots = [...jsFiles].filter(f => !pursFiles.has(f));

console.log('--- Comparison Results ---');

if (missingSnapshots.length === 0) {
  console.log('All .purs files have corresponding snapshots.');
} else {
  console.log('Missing snapshots (' + missingSnapshots.length + '):');
  missingSnapshots.forEach(f => console.log('  - ' + f + '.purs'));
}

if (orphanSnapshots.length === 0) {
  console.log('No orphan snapshots found.');
} else {
  console.log('Orphan snapshots (' + orphanSnapshots.length + '):');
  orphanSnapshots.forEach(f => console.log('  - ' + f + '.js'));
}

if (missingSnapshots.length === 0 && orphanSnapshots.length === 0) {
  console.log('Everything is in sync!');
}
