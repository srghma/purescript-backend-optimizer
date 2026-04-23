const fs = require('fs');
const path = require('path');

const srcDir = path.join(__dirname, 'backend-es/test-snapshots/src');

function extractModuleName(content) {
  // Matches "module Name" and then eventually "where"
  const match = content.match(/module\s+([a-zA-Z0-9.]+)/);
  return match ? match[1] : null;
}

const files = fs.readdirSync(srcDir).filter(f => f.endsWith('.purs'));
console.log(`Found ${files.length} .purs files.`);

console.log('--- Syncing .purs filenames with module names ---');
let processed = 0;
let failed = 0;

files.forEach(file => {
  const filePath = path.join(srcDir, file);
  const content = fs.readFileSync(filePath, 'utf8');
  const moduleName = extractModuleName(content);

  if (moduleName) {
    const expectedFile = moduleName + '.purs';
    if (file !== expectedFile) {
      const newPath = path.join(srcDir, expectedFile);
      console.log(`Renaming ${file} -> ${expectedFile}`);
      fs.renameSync(filePath, newPath);
    }
    processed++
  } else {
    console.log(`⚠️  Could not find module name in ${file}`);
    failed++
  }
});

console.log('Done.');
console.log(`Summary: ${processed} processed, ${failed} failed.`);
